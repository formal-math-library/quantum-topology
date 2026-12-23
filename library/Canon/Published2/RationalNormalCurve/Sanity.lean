/-
Tests for the rational normal curve.
-/
import Canon.Published2.RationalNormalCurve
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests for `Published2.RationalNormalCurve.veronese`

The values of the Veronese map are the rows of Mathlib's homogeneous Vandermonde matrices.  So any
`d + 1` different points of the rational normal curve of degree `d` are linearly independent.  The
curve of degree two is the conic `y₀ y₂ = y₁²`.
-/

namespace Published2.RationalNormalCurve.Sanity

variable {R : Type*} [CommRing R]

/-- Example: in degree two the fraction `p / q` goes to `(q², q p, p²)`. -/
theorem veronese_two (p q : R) : veronese 2 ![q, p] = ![q ^ 2, q * p, p ^ 2] := by
  ext i
  fin_cases i <;> simp [veronese, Fin.rev]

/-- Example: the fraction `2 / 3` goes to `(9, 6, 4)`. -/
theorem veronese_two_thirds : veronese 2 ![(3 : ℤ), 2] = ![9, 6, 4] := by
  decide

/-- The curve of degree two lies on a conic. -/
theorem veronese_mem_conic (x : Fin 2 → R) :
    veronese 2 x 0 * veronese 2 x 2 = veronese 2 x 1 ^ 2 := by
  change x 0 ^ 2 * x 1 ^ 0 * (x 0 ^ 0 * x 1 ^ 2) = (x 0 ^ 1 * x 1 ^ 1) ^ 2
  ring

/-- The values are the rows of the homogeneous Vandermonde matrices. -/
theorem veronese_eq_rectVandermonde {ι : Type*} (x : ι → Fin 2 → R) (d : ℕ) (i : ι) :
    veronese d (x i) = Matrix.rectVandermonde (fun i => x i 1) (fun i => x i 0) (d + 1) i :=
  funext fun _ => mul_comm _ _

/-- Any `d + 1` different points of the rational normal curve of degree `d` are linearly
independent. -/
theorem linearIndependent_veronese {K : Type*} [Field K] {d : ℕ} (x : Fin (d + 1) → Fin 2 → K)
    (hx : ∀ i j, i ≠ j → x i 0 * x j 1 ≠ x i 1 * x j 0) :
    LinearIndependent K fun i => veronese d (x i) := by
  have h : IsUnit (Matrix.projVandermonde (fun i => x i 1) fun i => x i 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_projVandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    rw [sub_ne_zero, mul_comm]
    exact hx i j (Finset.mem_Ioi.1 hj).ne
  exact (funext fun i => veronese_eq_rectVandermonde x d i) ▸ Matrix.linearIndependent_rows_of_isUnit h

end Published2.RationalNormalCurve.Sanity
