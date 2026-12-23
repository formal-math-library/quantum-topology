/-
Tests for the doubly warped metrics on three-space.
-/
import Canon.Published3.Riemannian.WarpedMetric
import Canon.Riemannian.Witnesses

/-!
# Tests for the doubly warped metrics

* The Euclidean metric in the cylindrical coordinates `(r cos θ, r sin θ, z)` is
  `dr² + r² dθ² + dz²`.
* The sectional curvatures of `dr² + f(r)² dμ² + h(r)² dλ²` are convex combinations of `-f''/f`,
  `-h''/h` and `-f'h'/(fh)`. For `f = a eʳ`, `h = b eʳ` and for `f = a sinh r`, `h = b cosh r` they
  are `-1`, and for `f = sin r`, `h = cos r` they are `1`.
* The form is positive definite exactly where neither `f` nor `h` vanishes.
* The metric `e^{2μ} (dr² + dμ² + dλ²)` is not doubly warped.
-/

namespace Published3.Riemannian.WarpedMetricSanity

open _root_.Riemannian (sectionalCurvature)

/-- The metric on two vectors. -/
theorem warpedMetric_apply (f h : ℝ → ℝ) (y u v : EuclideanSpace ℝ (Fin 3)) :
    warpedMetric f h y u v =
      u 0 * v 0 + f (y 0) ^ 2 * (u 1 * v 1) + h (y 0) ^ 2 * (u 2 * v 2) := by
  simp [warpedMetric]

/-- The metric is the one of the lemma library, in which its curvature is computed. -/
theorem warpedMetric_eq (f h : ℝ → ℝ) :
    warpedMetric f h = _root_.Riemannian.warpedMetric f h := by
  ext y u v
  rw [warpedMetric_apply, _root_.Riemannian.warpedMetric_apply]

/-- The metric `dr² + r² dμ² + (r + 1)² dλ²` at a point with `r = 2`: the coordinate vectors have
lengths `1`, `2` and `3` and are orthogonal. -/
theorem warpedMetric_values :
    let g := warpedMetric (fun r => r) (fun r => r + 1) !₂[2, 5, 7]
    g !₂[1, 0, 0] !₂[1, 0, 0] = 1 ∧ g !₂[0, 1, 0] !₂[0, 1, 0] = 4 ∧
      g !₂[0, 0, 1] !₂[0, 0, 1] = 9 ∧ g !₂[1, 0, 0] !₂[0, 1, 0] = 0 ∧
      g !₂[1, 0, 0] !₂[0, 0, 1] = 0 ∧ g !₂[0, 1, 0] !₂[0, 0, 1] = 0 := by
  simp [warpedMetric_apply]
  norm_num

section Cylindrical

/-- The cylindrical coordinates `(r, θ, z) ↦ (r cos θ, r sin θ, z)` of Euclidean space. -/
noncomputable def cylindrical (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y 0 * Real.cos (y 1), y 0 * Real.sin (y 1), y 2]

/-- The derivative of the cylindrical coordinates. -/
theorem fderiv_cylindrical (y u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ cylindrical y u = !₂[u 0 * Real.cos (y 1) - y 0 * (u 1 * Real.sin (y 1)),
      u 0 * Real.sin (y 1) + y 0 * (u 1 * Real.cos (y 1)), u 2] := by
  have hp (i : Fin 3) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) y := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hd : DifferentiableAt ℝ cylindrical y := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i
    exacts [((hp 0).mul (hp 1).cos).differentiableAt, ((hp 0).mul (hp 1).sin).differentiableAt,
      (hp 2).differentiableAt]
  have hi (i : Fin 3) : HasFDerivAt (fun z => cylindrical z i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ cylindrical y)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hd.hasFDerivAt
  ext i
  fin_cases i
  · have := congrArg (· u) ((hi 0).unique ((hp 0).mul (hp 1).cos))
    simp at this ⊢
    linarith
  · have := congrArg (· u) ((hi 1).unique ((hp 0).mul (hp 1).sin))
    simp at this ⊢
    linarith
  · simpa using congrArg (· u) ((hi 2).unique (hp 2))

/-- The Euclidean metric in cylindrical coordinates is `dr² + r² dθ² + dz²`. -/
theorem inner_fderiv_cylindrical (y u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (fderiv ℝ cylindrical y u) (fderiv ℝ cylindrical y v) =
      warpedMetric (fun r => r) (fun _ => 1) y u v := by
  simp only [fderiv_cylindrical, warpedMetric_apply, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  simp
  linear_combination (u 0 * v 0 + y 0 ^ 2 * (u 1 * v 1)) * Real.sin_sq_add_cos_sq (y 1)

end Cylindrical

section Curvature

variable {f h : ℝ → ℝ} {y u v : EuclideanSpace ℝ (Fin 3)}

/-- The sectional curvatures are convex combinations of `-f''/f`, `-h''/h` and `-f'h'/(fh)`. -/
theorem sectionalCurvature_convex (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (huv : LinearIndependent ℝ ![u, v]) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      sectionalCurvature (warpedMetric f h) y u v =
        α * (-deriv (deriv f) (y 0) / f (y 0)) + β * (-deriv (deriv h) (y 0) / h (y 0)) +
          γ * (-(deriv f (y 0) * deriv h (y 0)) / (f (y 0) * h (y 0))) := by
  rw [warpedMetric_eq]
  exact _root_.Riemannian.Warped.sectionalCurvature_convex hf hh hf0 hh0 huv

/-- For `f = a eʳ` and `h = b eʳ` the metric is hyperbolic. -/
theorem sectionalCurvature_exp {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric (fun r => a * Real.exp r) fun r => b * Real.exp r) y u v =
      -1 := by
  rw [warpedMetric_eq]
  exact _root_.Riemannian.Warped.sectionalCurvature_const_mul_exp ha hb y huv

/-- For `f = a sinh r` and `h = b cosh r`, near a core geodesic, the metric is hyperbolic. -/
theorem sectionalCurvature_sinh_cosh {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hy : y 0 ≠ 0)
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric (fun r => a * Real.sinh r) fun r => b * Real.cosh r) y u v =
      -1 := by
  rw [warpedMetric_eq]
  exact _root_.Riemannian.Warped.sectionalCurvature_sinh_cosh ha hb hy huv

/-- For `f = sin r` and `h = cos r` the metric has curvature `1`. -/
theorem sectionalCurvature_sin_cos (hs : Real.sin (y 0) ≠ 0) (hc : Real.cos (y 0) ≠ 0)
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric Real.sin Real.cos) y u v = 1 := by
  rw [warpedMetric_eq]
  exact _root_.Riemannian.Warped.sectionalCurvature_sin_cos hs hc huv

end Curvature

/-- The form is positive definite exactly where neither of the two functions vanishes. -/
theorem forall_pos_iff (f h : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (∀ u, u ≠ 0 → 0 < warpedMetric f h y u u) ↔ f (y 0) ≠ 0 ∧ h (y 0) ≠ 0 := by
  simp only [warpedMetric_apply]
  refine ⟨fun H => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun ⟨hf, hh⟩ u hu => ?_⟩
  · simpa [h0] using H (EuclideanSpace.single 1 1) (by simp)
  · simpa [h0] using H (EuclideanSpace.single 2 1) (by simp)
  · have h0 := mul_self_nonneg (u 0)
    have h1 := mul_nonneg (sq_nonneg (f (y 0))) (mul_self_nonneg (u 1))
    have h2 := mul_nonneg (sq_nonneg (h (y 0))) (mul_self_nonneg (u 2))
    refine (add_nonneg (add_nonneg h0 h1) h2).lt_of_ne' fun he => hu ?_
    have e0 : u 0 * u 0 = 0 := by linarith
    have e1 : f (y 0) ^ 2 * (u 1 * u 1) = 0 := by linarith
    have e2 : h (y 0) ^ 2 * (u 2 * u 2) = 0 := by linarith
    ext i
    fin_cases i <;> simp_all

/-- For `f = h = 1` the metric is the Euclidean one. -/
theorem warpedMetric_one (y u v : EuclideanSpace ℝ (Fin 3)) :
    warpedMetric (fun _ => 1) (fun _ => 1) y u v = inner ℝ u v := by
  simp [warpedMetric_apply, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The metric `e^{2μ} (dr² + dμ² + dλ²)` is not doubly warped: it depends on the coordinate `μ`. -/
theorem exp_smul_ne_warpedMetric (f h : ℝ → ℝ) :
    (fun y => Real.exp (2 * y 1) • warpedMetric (fun _ => 1) (fun _ => 1) y) ≠
      warpedMetric f h := fun H => by
  have := congrArg (fun g => g (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)) H
  simp [warpedMetric_apply] at this

end Published3.Riemannian.WarpedMetricSanity
