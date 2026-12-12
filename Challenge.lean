/-
  Erdős Problem 661, variant `lenz` — Challenge (Palomar-style package).

  Theorem statement copied verbatim from
  `FormalConjectures/ErdosProblems/661.lean`
  (google-deepmind/formal-conjectures, `main`
  9c07ad104a66d835e6318480010d5c17f940adec, fetched live 2026-12-12;
  Apache License 2.0), where `erdos_661.variants.lenz` is stated as
  `research solved` with a `sorry` and no `formal_proof` link. A
  Palomar registry scan on 2026-12-12 found no entry for
  `erdos_661`. The variant needs no custom definitions from that file
  (`crossDistanceSet` / `minimalCrossDistances` are not used), so
  none are included here.

  Classical Lenz construction (two orthogonal circles of radius
  `1/√2` in `ℝ⁴`), formalized from first principles in
  `Solution.lean` — not new mathematics. `Solution.lean` does not
  import this file (Palomar convention: the comparator checks the two
  agree). The main Erdős 661 question is open and is not claimed.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card

open Finset

namespace Erdos661

/--
In `ℝ⁴` Lenz observed (as stated on erdosproblems.com/661) that for every `n` there are
`2n` distinct points `x_1,…,x_n,y_1,…,y_n∈ ℝ⁴` with `d(x_i,y_j)=1` for all
`i,j`: take the `x_i` on the circle of radius `1/√2` about the origin in the plane of the
first two coordinates, and the `y_j` on the circle of radius `1/√2` about the origin in the
plane of the last two coordinates.
(Verbatim from formal-conjectures, Apache-2.0.)
-/
theorem erdos_661.variants.lenz (n : ℕ) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧ Disjoint A B ∧
      ∀ x ∈ A, ∀ y ∈ B, dist x y = 1 := by
  sorry

end Erdos661
