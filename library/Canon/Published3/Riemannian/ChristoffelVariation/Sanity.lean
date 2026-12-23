/-
Tests for the variation of the Christoffel symbols.
-/
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Published3.Riemannian.ChristoffelVariation
import Canon.Published3.Riemannian.CovariantTensor.Sanity
import Canon.Published3.Riemannian.TwoTensor

/-!
# Tests for the variation of the Christoffel symbols

* For a smooth family of metrics it is the derivative in time of the Christoffel symbols.
* With the velocity `-2 Ric` of the Ricci flow the lowered tensor is
  `-(∇_i R_jl + ∇_j R_il - ∇_l R_ij)`.
* The symbols do not change when the metric is only rescaled.
* For the Euclidean metric of the plane and the velocity `x dy²` the symbol `Γ^y_xy` changes at the
  rate `1/2`, and `Γ^x_yy` at the rate `-1/2`.
-/

namespace Published3.Riemannian.ChristoffelVariationSanity

open _root_.Riemannian

variable {n : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {y : EuclideanSpace ℝ (Fin n)}

/-- The covariant derivative of a two-tensor in the notation of the calculations in coordinates. -/
theorem covariantDerivative_eq_cov2 (h : CovariantTensor n 2) (a i j : Fin n) :
    covariantDerivative g h ![a, i, j] y = Coord.cov2 g (fun p q => h ![p, q]) a i j y := by
  rw [covariantDerivative_twoTensor, Coord.cov2, sub_sub]
  rfl

/-- When the metrics `G t` vary smoothly with the velocity `h`, the Christoffel symbols vary with
the velocity `christoffelVariation (G t) h`. -/
theorem hasDerivWithinAt_christoffel
    {G : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} (hG : Coord.IsMetricFamilyOn G I U) {t : ℝ}
    (ht : t ∈ I) {h : CovariantTensor n 2}
    (hh : ∀ z ∈ U, ∀ a b, HasDerivWithinAt
      (fun s => G s z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) (h ![a, b] z) I t)
    (hy : y ∈ U) (k i j : Fin n) :
    HasDerivWithinAt
      (fun s => christoffel (G s) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) k)
      (christoffelVariation (G t) h y k i j) I t := by
  refine (hG.hasDerivWithinAt_gamma (h := fun a b => h ![a, b]) ht hh hy k i j).congr_deriv ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [christoffelVariationLower, ← covariantDerivative_eq_cov2]
  rw [inverseMetric_comm ((hG.isMetricOn t ht).symm y)]
  rfl

/-- The covariant derivative of a multiple of a two-tensor. -/
theorem covariantDerivative_const_mul {h : CovariantTensor n 2}
    (hd : ∀ i j, DifferentiableAt ℝ (h ![i, j]) y) (c : ℝ) (a i j : Fin n) :
    covariantDerivative g (fun I z => c * h I z) ![a, i, j] y =
      c * covariantDerivative g h ![a, i, j] y := by
  rw [covariantDerivative_twoTensor, covariantDerivative_twoTensor,
    ((hd i j).hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul, mul_sub, mul_add, Finset.mul_sum]
  exact congrArg₂ _ rfl (congrArg₂ _ (Finset.sum_congr rfl fun k _ => by ring)
    (Finset.sum_congr rfl fun k _ => by ring))

/-- With the velocity `-2 Ric` of the Ricci flow the lowered tensor is
`-(∇_i R_jl + ∇_j R_il - ∇_l R_ij)`. -/
theorem christoffelVariationLower_ricci
    (hd : ∀ i j, DifferentiableAt ℝ (ricciComponents g ![i, j]) y) (i j l : Fin n) :
    christoffelVariationLower g (fun I z => -2 * ricciComponents g I z) ![i, j, l] y =
      -(covariantDerivative g (ricciComponents g) ![i, j, l] y +
        covariantDerivative g (ricciComponents g) ![j, i, l] y -
        covariantDerivative g (ricciComponents g) ![l, i, j] y) := by
  simp only [christoffelVariationLower, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, covariantDerivative_const_mul hd]
  ring

/-- The Christoffel symbols do not change when the metric is rescaled: the variation for the
velocity `c g` is zero. -/
theorem christoffelVariation_rescaling (hg : ∀ z u v, g z u v = g z v u) (hy : (g y).IsInvertible)
    (hd : DifferentiableAt ℝ g y) (c : ℝ) (k i j : Fin n) :
    christoffelVariation g (fun I z => c * g z (EuclideanSpace.single (I 0) 1)
      (EuclideanSpace.single (I 1) 1)) y k i j = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  have h : ∀ a b c', covariantDerivative g (fun I z => c * g z (EuclideanSpace.single (I 0) 1)
      (EuclideanSpace.single (I 1) 1)) ![a, b, c'] y = 0 := fun a b c' => by
    rw [covariantDerivative_const_mul (h := fun I z => g z (EuclideanSpace.single (I 0) 1)
      (EuclideanSpace.single (I 1) 1)) (fun i j => ?_) c, covariantDerivative_metric hg hy hd,
      mul_zero]
    exact (hd.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  simp [christoffelVariationLower, h]

/-- For the Euclidean metric of the plane and the velocity `x dy²` the symbols `Γ^y_xy = Γ^y_yx`
change at the rate `1/2`, `Γ^x_yy` at the rate `-1/2`, and the others do not change. -/
theorem christoffelVariation_plane (y : EuclideanSpace ℝ (Fin 2)) (k i j : Fin 2) :
    christoffelVariation (fun _ => innerSL ℝ) (fun I z => if I = ![1, 1] then z 0 else 0) y k i j =
      if k = 1 ∧ i ≠ j then 1 / 2 else if k = 0 ∧ i = 1 ∧ j = 1 then -1 / 2 else 0 := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [christoffelVariation, christoffelVariationLower, covariantDerivative_twoTensor,
      Constant.christoffel_eq_zero, inverseMetric_innerSL, Matrix.one_apply, h0.fderiv]

end Published3.Riemannian.ChristoffelVariationSanity
