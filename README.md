# Erdős Problem 661, variant `lenz`: Lenz's two circles in `ℝ⁴`

**Label: unconditional classical formalization, proved from first
principles — not new mathematics, not a novel resolution, not
conditional, not a reduction.** Registry-formalization row only.

For every `n` there are two disjoint `n`-point sets `A, B` in
`EuclideanSpace ℝ (Fin 4)` with every cross distance `dist x y = 1`
(statement verbatim from google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/661.lean`, main
`9c07ad104a66d835e6318480010d5c17f940adec`, fetched live 2026-12-12,
Apache-2.0; there the variant is `research solved` with a `sorry`
and no `formal_proof` link). A Palomar registry scan on 2026-12-12
found no entry for `erdos_661`, so no proof was ported;
`Solution.lean` is original. The variant needs no custom definitions
from the formal-conjectures file (`crossDistanceSet` /
`minimalCrossDistances` are not used), so comparator
`definition_names` is empty.

| Theorem | Statement | Source |
|---|---|---|
| `Erdos661.erdos_661.variants.lenz` | `∀ n, ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧ Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, dist x y = 1` | Lenz's observation, via [erdosproblems.com/661](https://www.erdosproblems.com/661) |

Not claimed: the main Erdős 661 question (open: is the minimal
number of distinct cross distances for `2n` points in `ℝ²`
`o(n / √(log n))`?), nor the `grid_upper_bound` and
`little_o_distinct_distances` variants.

## Proof

Lenz's construction: `A` on the circle of radius `1/√2` about the
origin in the plane of the first two coordinates, `B` on the circle
of radius `1/√2` in the plane of the last two coordinates.
Parametrized without trigonometry: for `k < n`, with
`aₖ = k / (2(n+1)) < 1/2`, the points are
`(aₖ, √(1/2 − aₖ²), 0, 0)` and `(0, 0, aₖ, √(1/2 − aₖ²))`.
Distinctness within each set is read off the `aₖ` coordinate;
disjointness because a common point would have first two
coordinates `0` (from `B`) yet `√(1/2 − aₖ²) ≠ 0` on `A`; every
cross distance squared is `1/2 + 1/2 = 1`. Boundary `n = 0` is the
same construction (`A = B = ∅`).

No `sorry`, `admit`, or `native_decide` in the solution path; no
extra axioms.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit
python3 scripts/check-statements.py
```

CI builds both modules, requires the theorem to depend only on
`propext`, `Classical.choice`, `Quot.sound`, and runs statement
checks with falsifier controls (mutated `dist = 2`, mutated
`Fin 3`, and injected `sorry` must be rejected) plus a numeric
control of the construction for `n ∈ {0, 1, 2, 5, 50}`.
`Challenge.lean` carries the comparator `sorry` by design; the
solution path has none.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
