/-
  Erdős Problem 661, variant `lenz`: for every `n` there are `2n`
  distinct points in `ℝ⁴`, split into two sets `A, B` of `n` points
  each, with every cross distance `d(x, y) = 1` (Lenz's observation,
  as stated on erdosproblems.com/661).

  Label: unconditional classical formalization, proved from first
  principles in this file — not new mathematics, not a novel
  resolution, not conditional, not a reduction. No proof was ported:
  formal-conjectures `main`
  9c07ad104a66d835e6318480010d5c17f940adec (fetched live 2026-12-12)
  states `erdos_661.variants.lenz` as `research solved` with a
  `sorry` and no `formal_proof` link, and a Palomar registry scan on
  2026-12-12 found no entry for `erdos_661`. The theorem statement
  below is copied verbatim from formal-conjectures (Apache License
  2.0); the variant needs no custom definitions from that file
  (`crossDistanceSet` / `minimalCrossDistances` are not used), so
  none are included. Everything else is original to this package.
  No `native_decide`, no extra axioms. The main Erdős 661 question
  (the `o(n / √(log n))` problem in `ℝ²`) is open and not claimed.

  Proof (Lenz's two circles). `A` consists of `n` points on the
  circle of radius `1/√2` about the origin in the plane of the first
  two coordinates, `B` of `n` points on the circle of radius `1/√2`
  in the plane of the last two coordinates. Points are parametrized
  without trigonometry: for `k < n`, with `aₖ = k / (2(n+1)) < 1/2`,
  the `A`-point is `(aₖ, √(1/2 - aₖ²), 0, 0)` and the `B`-point is
  `(0, 0, aₖ, √(1/2 - aₖ²))`. Distinctness within each set is read
  off the `aₖ` coordinate; disjointness because a common point would
  have all coordinates `0`, contradicting `‖x‖² = 1/2`; and every
  cross distance squared is `1/2 + 1/2 = 1`. The boundary case
  `n = 0` is the same construction (`A = B = ∅`).
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

open Finset

namespace Erdos661

/-- The `k`-th point of `A`: `(aₖ, √(1/2 - aₖ²), 0, 0)` with
`aₖ = k / (2(n+1))`. -/
private noncomputable def ptA (n k : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(k : ℝ) / (2 * (n + 1)), Real.sqrt (1 / 2 - ((k : ℝ) / (2 * (n + 1))) ^ 2), 0, 0]

/-- The `k`-th point of `B`: `(0, 0, aₖ, √(1/2 - aₖ²))` with
`aₖ = k / (2(n+1))`. -/
private noncomputable def ptB (n k : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, (k : ℝ) / (2 * (n + 1)), Real.sqrt (1 / 2 - ((k : ℝ) / (2 * (n + 1))) ^ 2)]

/-- For `k < n`, the parameter `aₖ = k / (2(n+1))` satisfies
`aₖ ^ 2 ≤ 1 / 2`, so the square root in `ptA` / `ptB` is genuine. -/
private lemma param_sq_le {n k : ℕ} (hk : k < n) :
    ((k : ℝ) / (2 * (n + 1))) ^ 2 ≤ 1 / 2 := by
  have h1 : (k : ℝ) < (n : ℝ) + 1 := by
    have : k < n + 1 := by omega
    exact_mod_cast this
  have h2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hlt : (k : ℝ) / (2 * ((n : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_iff₀ h2]
    linarith
  have hnn : (0 : ℝ) ≤ (k : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
  nlinarith

/-- Squared norm of an `A`-point is `1 / 2`. -/
private lemma sumsq_ptA {n k : ℕ} (hk : k < n) :
    ∑ i, (ptA n k i) ^ 2 = 1 / 2 := by
  have h := param_sq_le hk
  rw [Fin.sum_univ_four]
  simp only [ptA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 / 2 - ((k : ℝ) / (2 * (n + 1))) ^ 2)]
  ring

/-- Squared norm of a `B`-point is `1 / 2`. -/
private lemma sumsq_ptB {n k : ℕ} (hk : k < n) :
    ∑ i, (ptB n k i) ^ 2 = 1 / 2 := by
  have h := param_sq_le hk
  rw [Fin.sum_univ_four]
  simp only [ptB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 / 2 - ((k : ℝ) / (2 * (n + 1))) ^ 2)]
  ring

/-- `ptA n` is injective on `range n` (read off coordinate `0`). -/
private lemma ptA_injOn (n : ℕ) : Set.InjOn (ptA n) (Finset.range n) := by
  intro i _ j _ h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  simp only [ptA, Matrix.cons_val_zero] at h0
  have hd : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hcast : (i : ℝ) = (j : ℝ) := by
    have := (div_eq_div_iff hd hd).mp h0
    exact mul_right_cancel₀ hd this
  exact_mod_cast hcast

/-- `ptB n` is injective on `range n` (read off coordinate `2`). -/
private lemma ptB_injOn (n : ℕ) : Set.InjOn (ptB n) (Finset.range n) := by
  intro i _ j _ h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  simp only [ptB, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  have hd : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hcast : (i : ℝ) = (j : ℝ) := by
    have := (div_eq_div_iff hd hd).mp h2
    exact mul_right_cancel₀ hd this
  exact_mod_cast hcast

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
  refine ⟨(Finset.range n).image (ptA n), (Finset.range n).image (ptB n),
    ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (ptA_injOn n), Finset.card_range]
  · rw [Finset.card_image_of_injOn (ptB_injOn n), Finset.card_range]
  · -- A common point would have coordinates `0, 1` equal to `0` (from
    -- `B`) and coordinates `2, 3` equal to `0` (from `A`), hence
    -- squared norm `0 ≠ 1 / 2`.
    rw [Finset.disjoint_left]
    rintro x hx hxB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hxB
    rw [Finset.mem_range] at hi hj
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) hEq
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) hEq
    simp only [ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    -- `hEq : ptB n j = ptA n i`, so `h0 : 0 = aᵢ` and
    -- `h1 : 0 = √(1 / 2 - aᵢ ^ 2)`.
    have ha : (i : ℝ) / (2 * (n + 1)) = 0 := h0.symm
    have hs : Real.sqrt (1 / 2 - ((i : ℝ) / (2 * (n + 1))) ^ 2) = 0 := h1.symm
    rw [ha] at hs
    have hsqrt : Real.sqrt (1 / 2 : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    exact hsqrt (by simpa using hs)
  · rintro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hi hj
    have hi' := param_sq_le hi
    have hj' := param_sq_le hj
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
    simp only [ptA, ptB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_three, Real.dist_eq, sq_abs, sub_zero, zero_sub, neg_sq]
    rw [show ((i : ℝ) / (2 * (n + 1))) ^ 2
          + (Real.sqrt (1 / 2 - ((i : ℝ) / (2 * (n + 1))) ^ 2)) ^ 2
          + ((j : ℝ) / (2 * (n + 1))) ^ 2
          + (Real.sqrt (1 / 2 - ((j : ℝ) / (2 * (n + 1))) ^ 2)) ^ 2 = 1 by
        rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤
              1 / 2 - ((i : ℝ) / (2 * (n + 1))) ^ 2),
          Real.sq_sqrt (by linarith : (0 : ℝ) ≤
              1 / 2 - ((j : ℝ) / (2 * (n + 1))) ^ 2)]
        ring]
    exact Real.sqrt_one

end Erdos661

#print axioms Erdos661.erdos_661.variants.lenz
