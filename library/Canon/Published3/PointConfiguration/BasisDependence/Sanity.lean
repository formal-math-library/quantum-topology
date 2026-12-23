/-
Tests of the affine dependence between an affine basis and a point.
-/
import Canon.Published3.PointConfiguration.BasisDependence
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import Mathlib.Tactic.Linarith

/-!
# Tests of the affine dependence between an affine basis and a point

* It is an affine dependence: the coefficients add up to zero, and so do the points with these
  coefficients; every other affine dependence of these points is a multiple of it.
* For a point of the basis only two coefficients are not zero.
* The middle of two points has the dependence with the coefficients `1`, `-1/2` and `-1/2`.
-/

namespace Published3.PointConfigurationSanity

open PointConfiguration

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] (b : AffineBasis ι ℝ E) (x : E)

/-- The coefficients add up to zero. -/
theorem sum_basisDependence [Fintype ι] : ∑ o, basisDependence b x o = 0 := by
  simp [Fintype.sum_option, basisDependence, b.sum_coord_apply_eq_one]

/-- The points with the coefficients add up to zero. -/
theorem sum_basisDependence_smul [Fintype ι] : ∑ o, basisDependence b x o • (o.elim x b : E) = 0 := by
  simp [Fintype.sum_option, basisDependence, b.linear_combination_coord_eq_self]

/-- Every affine dependence of the basis points and `x` is a multiple of this one. -/
theorem eq_smul_basisDependence [Fintype ι] {c : Option ι → ℝ} (h0 : ∑ o, c o = 0)
    (h1 : ∑ o, c o • (o.elim x b : E) = 0) : c = c none • basisDependence b x := by
  rw [Fintype.sum_option] at h0 h1
  have h := affineIndependent_iff.1 b.ind Finset.univ (fun i => c (some i) + c none * b.coord i x)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one]; linarith) (by
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
        b.linear_combination_coord_eq_self]
      rw [add_comm]
      exact h1)
  funext o
  obtain _ | i := o
  · simp [basisDependence]
  · have := h i (Finset.mem_univ i)
    simp only [basisDependence, Pi.smul_apply, smul_eq_mul]
    linarith

/-- For a point of the basis the dependence says that it is equal to itself. -/
theorem basisDependence_self [DecidableEq ι] (i j : ι) :
    basisDependence b (b i) (some j) = if j = i then -1 else 0 := by
  simp only [basisDependence, b.coord_apply]
  split_ifs <;> simp

/-- The dependence of two points and the point in their middle. -/
theorem basisDependence_midpoint [DecidableEq ι] {i j : ι} (h : i ≠ j) (o : Option ι) :
    basisDependence b (midpoint ℝ (b i) (b j)) o =
      if o = none then 1 else if o = some i ∨ o = some j then -(1 / 2) else 0 := by
  obtain _ | l := o
  · rfl
  · rw [basisDependence, (b.coord l).map_midpoint, midpoint_eq_smul_add, b.coord_apply,
      b.coord_apply]
    by_cases hi : l = i
    · subst hi
      simp [h]
    · rcases eq_or_ne l j with rfl | hj
      · simp [hi]
      · simp [hi, hj]

end Published3.PointConfigurationSanity
