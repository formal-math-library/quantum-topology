/-
Tests for the Christoffel symbols of the first kind.
-/
import Canon.Published3.Riemannian.ChristoffelFirstKind
import Canon.Riemannian.Witnesses

/-!
# Tests for the Christoffel symbols of the first kind

* On `ℝⁿ` they are given by the index formula with the coefficients of the metric.
* Where the metric is invertible they are the symbols of the second kind with the upper index
  lowered; they are symmetric in the first two vectors and determine the derivative of the metric.
* For `dr² + f(r)² dμ² + h(r)² dλ²` all 27 symbols are computed; six of them do not vanish.
* They are no tensor: for the flat plane they vanish in cartesian coordinates, not in polar ones.
-/

namespace Published3.Riemannian

open _root_.Riemannian (christoffel warpedMetric E3)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}

/-- The index formula `Γᵢⱼₖ = ½ (∂ᵢ gⱼₖ + ∂ⱼ gᵢₖ − ∂ₖ gᵢⱼ)` on `ℝⁿ`. -/
theorem christoffelFirstKind_coordinates {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ g y)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ z i j, G z i j = g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (i j k : Fin n) :
    christoffelFirstKind g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) =
      1 / 2 * (fderiv ℝ (fun z => G z j k) y (EuclideanSpace.single i 1)
        + fderiv ℝ (fun z => G z i k) y (EuclideanSpace.single j 1)
        - fderiv ℝ (fun z => G z i j) y (EuclideanSpace.single k 1)) := by
  have h : ∀ a b c : Fin n, fderiv ℝ (fun z => G z a b) y (EuclideanSpace.single c 1) =
      fderiv ℝ g y (EuclideanSpace.single c 1) (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) := fun a b c => by
    have h1 : (fun z => G z a b) = fun z => g z (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) := funext fun z => hG z a b
    rw [h1, ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single a 1) y)).clm_apply
      (hasFDerivAt_const (EuclideanSpace.single b 1) y)).fderiv]
    simp
  rw [h, h, h, christoffelFirstKind, _root_.Riemannian.christoffelLower]
  simp

/-- Lowering the upper index of the symbols of the second kind gives those of the first kind,
where the metric is invertible. -/
theorem apply_christoffel_eq_firstKind (hy : (g y).IsInvertible) (u v w : E) :
    g y (christoffel g y u v) w = christoffelFirstKind g y u v w := by
  rw [christoffel, hy.self_apply_inverse, christoffelFirstKind]

/-- The symbols of a symmetric metric are symmetric in the first two vectors. -/
theorem christoffelFirstKind_symm (hg : ∀ z u v, g z u v = g z v u) (y u v w : E) :
    christoffelFirstKind g y u v w = christoffelFirstKind g y v u w := by
  rw [christoffelFirstKind, christoffelFirstKind, _root_.Riemannian.LeviCivita.christoffelLower_apply,
    _root_.Riemannian.LeviCivita.christoffelLower_apply,
    _root_.Riemannian.LeviCivita.fderiv_symm hg y w u v]
  ring

/-- Two symbols give the derivative of a symmetric metric: `∂ᵢ gⱼₖ = Γᵢⱼₖ + Γᵢₖⱼ`. -/
theorem christoffelFirstKind_add (hg : ∀ z u v, g z u v = g z v u) (y u v w : E) :
    christoffelFirstKind g y u v w + christoffelFirstKind g y u w v = fderiv ℝ g y u v w := by
  have h := _root_.Riemannian.LeviCivita.fderiv_symm hg y
  rw [christoffelFirstKind, christoffelFirstKind, _root_.Riemannian.LeviCivita.christoffelLower_apply,
    _root_.Riemannian.LeviCivita.christoffelLower_apply, h u w v]
  ring

/-- The symbols of a constant metric vanish. -/
theorem christoffelFirstKind_const (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    christoffelFirstKind (fun _ => B) y u v w = 0 := by
  simp [christoffelFirstKind, _root_.Riemannian.christoffelLower]

end General

/-- The symbols of `dr² + f(r)² dμ² + h(r)² dλ²`: the six that do not vanish are
`Γ₁₂₂ = Γ₂₁₂ = f f'`, `Γ₂₂₁ = −f f'`, `Γ₁₃₃ = Γ₃₁₃ = h h'` and `Γ₃₃₁ = −h h'`. -/
theorem christoffelFirstKind_warped {f h : ℝ → ℝ} {y : E3} (hf : DifferentiableAt ℝ f (y 0))
    (hh : DifferentiableAt ℝ h (y 0)) (u v w : E3) :
    christoffelFirstKind (warpedMetric f h) y u v w =
      f (y 0) * deriv f (y 0) * (u 0 * v 1 * w 1 + u 1 * v 0 * w 1 - u 1 * v 1 * w 0) +
        h (y 0) * deriv h (y 0) * (u 0 * v 2 * w 2 + u 2 * v 0 * w 2 - u 2 * v 2 * w 0) := by
  rw [christoffelFirstKind, _root_.Riemannian.christoffelLower]
  simp [_root_.Riemannian.fderiv_warpedMetric_apply hf hh]
  ring

/-- In cylindrical coordinates of flat space the symbol `Γ₂₂₁` at the distance `2` from the axis is
`−2`, although the symbols of the same metric vanish in cartesian coordinates. -/
theorem christoffelFirstKind_cylindrical :
    christoffelFirstKind (warpedMetric (fun r => r) fun _ => 1) !₂[2, 0, 0] !₂[0, 1, 0] !₂[0, 1, 0]
      !₂[1, 0, 0] = -2 := by
  rw [christoffelFirstKind_warped (f := fun r => r) (h := fun _ => 1) differentiableAt_id
    (differentiableAt_const _)]
  simp

end Published3.Riemannian
