import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# A smooth bound of linear maps of coordinates

The squares of the entries bound a linear map on vectors of bounded coordinates, smoothly in the
map.

## Main definitions

* `TangleGeneral.Higher.linearBound L`: the bound.
-/

open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- A smooth bound of a linear map on vectors of coordinates within one. -/
def linearBound {p q : ℕ} (L : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)) : ℝ :=
  ∑ a, (1 + ∑ i, L (Pi.single a 1) i ^ 2)

/-- It bounds the coordinates of the values. -/
theorem abs_apply_le_linearBound {p q : ℕ} (L : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ))
    {v : Fin p → ℝ} {C : ℝ} (hv : ∀ a, |v a| ≤ C) (i : Fin q) : |L v i| ≤ linearBound L * C := by
  rw [linearBound, Finset.sum_mul]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul ?_ (hv a) (abs_nonneg _) (by positivity)
  have hle := Finset.single_le_sum (f := fun i ↦ L (Pi.single a 1) i ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (L (Pi.single a 1) i - 1),
    sq_nonneg (L (Pi.single a 1) i + 1)]

/-- It is smooth in the map. -/
theorem contDiff_linearBound {p q : ℕ} : ContDiff ℝ ∞ (linearBound (p := p) (q := q)) :=
  ContDiff.sum fun _ _ ↦ contDiff_const.add (ContDiff.sum fun i _ ↦
    ((contDiff_apply ℝ ℝ i).comp (contDiff_id.clm_apply contDiff_const)).pow 2)

/-- Bounds of linear maps are nonnegative. -/
theorem linearBound_nonneg {a b : ℕ} (L : (Fin a → ℝ) →L[ℝ] (Fin b → ℝ)) : 0 ≤ linearBound L :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end TangleGeneral.Higher
