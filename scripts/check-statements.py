#!/usr/bin/env python3
"""QA controls for the Erdős 661 (Lenz variant) package.

Positive controls:
  * Challenge.lean and Solution.lean carry the identical theorem
    signature for erdos_661.variants.lenz, verbatim from
    formal-conjectures main 9c07ad10 (Fin 4, dist = 1, both cards,
    Disjoint).
  * Solution.lean has no sorry / admit / native_decide / axiom
    declarations (comments stripped before scanning).
  * Numeric control: the construction's coordinates satisfy
    cross-distance exactly 1 (to float precision), points within
    each side are distinct, and A/B are disjoint, for n in
    {0, 1, 2, 5, 50} (n = 0 is the boundary case: A = B = empty).
Negative (falsifier) controls: the checker must reject a mutated
signature (dist = 2), a mutated ambient dimension (Fin 3), and an
injected sorry — verified by self-test below, so a checker that
cannot fail is not shipped. These mutations are also mathematically
false/unprovable as stated (in R^3 no such configuration exists for
large n; dist = 2 with radius-1/sqrt(2) circles is impossible),
which is the point of the control.
Boundary control: n = 0 included in the numeric control; the Lean
construction is the same image-over-range for every n.
"""
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

THEOREM_SIG = (
    "theorem erdos_661.variants.lenz (n : ℕ) :\n"
    "    ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧ Disjoint A B ∧\n"
    "      ∀ x ∈ A, ∀ y ∈ B, dist x y = 1"
)


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*? -/", "", text, flags=re.S)
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def check(challenge: str, solution: str) -> list[str]:
    errors = []
    for label, text in [("Challenge", challenge), ("Solution", solution)]:
        if THEOREM_SIG not in text:
            errors.append(f"{label}: exact signature missing")
        if "namespace Erdos661" not in text:
            errors.append(f"{label}: namespace Erdos661 missing")
    code = strip_comments(solution)
    for bad in ["sorry", "admit", "native_decide", "\naxiom "]:
        if bad in code:
            errors.append(f"Solution: forbidden token '{bad.strip()}' present")
    return errors


def numeric_control() -> list[str]:
    errors = []
    for n in [0, 1, 2, 5, 50]:
        A, B = [], []
        for k in range(n):
            a = k / (2 * (n + 1))
            s = math.sqrt(0.5 - a * a)
            A.append((a, s, 0.0, 0.0))
            B.append((0.0, 0.0, a, s))
        if len(set(A)) != n or len(set(B)) != n:
            errors.append(f"n={n}: points not distinct within a side")
        if set(A) & set(B):
            errors.append(f"n={n}: A and B not disjoint")
        for x in A:
            if abs(sum(c * c for c in x) - 0.5) > 1e-12:
                errors.append(f"n={n}: A point off circle radius 1/sqrt(2)")
            for y in B:
                d = math.dist(x, y)
                if abs(d - 1.0) > 1e-12:
                    errors.append(f"n={n}: cross distance {d} != 1")
    return errors


def main() -> int:
    # No bare `assert` anywhere: every guard is an explicit check, so
    # the checker behaves identically under `python3 -O`.
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()

    errors = check(challenge, solution) + numeric_control()
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    print("OK: signature match (Fin 4, dist = 1); no sorry/admit/"
          "native_decide/axiom; numeric construction exact for "
          "n in {0,1,2,5,50}")

    # Falsifier controls: mutations must be rejected.
    mut_dist = solution.replace("dist x y = 1", "dist x y = 2")
    if not check(challenge, mut_dist):
        print("FAIL: falsifier control — dist = 2 mutation accepted")
        return 1
    mut_dim = solution.replace("EuclideanSpace ℝ (Fin 4)",
                               "EuclideanSpace ℝ (Fin 3)")
    if not check(challenge, mut_dim):
        print("FAIL: falsifier control — Fin 3 mutation accepted")
        return 1
    mut_sorry = solution + "\ntheorem bogus : True := by sorry\n"
    if not check(challenge, mut_sorry):
        print("FAIL: falsifier control — sorry injection accepted")
        return 1
    print("OK: falsifier controls reject dist=2 / Fin 3 / sorry injection")
    return 0


if __name__ == "__main__":
    sys.exit(main())
