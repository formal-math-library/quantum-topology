/-
Tests for the rate of the potential and for Perelman's differential Harnack function.
-/
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Lemmas.Links3.Riemannian.RoundSphere
import Canon.Published3.Riemannian.PerelmanPotential
import Canon.Published3.Riemannian.ScalarCurvature.Sanity

/-!
# Tests for `Published3.Riemannian.potentialRate` and `Published3.Riemannian.perelmanHarnack`

* The Gaussian potential `|x|² / (4 (T - t))` on flat space solves the equation for `∂_t f`, and its
  Harnack function vanishes.
* The values for constant potentials on the unit sphere.
* If `f` has the given rate, then `(4πτ)^(-n/2) e^(-f)` satisfies the conjugate heat equation.
-/

namespace Published3.Riemannian.PerelmanPotentialSanity

open _root_.Riemannian (centralMetric IsMetricOn)

variable {n : ℕ}

/-- Value. On flat space the rate of the Gaussian potential `|x|² / (4τ)` is `|x|² / (4τ²)`. -/
theorem potentialRate_gaussian (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    potentialRate (fun _ => innerSL ℝ) (fun x => ‖x‖ ^ 2 / (4 * τ)) τ y = ‖y‖ ^ 2 / (4 * τ ^ 2) := by
  rw [potentialRate, FlatMetric.laplacian_gaussian, FlatMetric.gradient_gaussian,
    FlatMetric.scalarCurvature_eq_zero, innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Example. On flat space the Gaussian potential at the scale `τ = T - t` solves Perelman's
equation for the potential, for `t < T`. -/
theorem hasDerivAt_gaussian {T t : ℝ} (ht : t < T) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s => ‖y‖ ^ 2 / (4 * (T - s)))
      (potentialRate (fun _ => innerSL ℝ) (fun x => ‖x‖ ^ 2 / (4 * (T - t))) (T - t) y) t := by
  have h : T - t ≠ 0 := (sub_pos.2 ht).ne'
  rw [potentialRate_gaussian]
  have h1 := ((((hasDerivAt_id' t).const_sub T).const_mul 4).fun_inv
    (mul_ne_zero four_ne_zero h)).const_mul (‖y‖ ^ 2)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => div_eq_mul_inv _ _)
  field_simp

/-- Value. A constant potential on the unit sphere has the rate `n / (2τ) - n (n - 1)`, so it is at
rest at the scale `1 / (2 (n - 1))`. -/
theorem potentialRate_sphere (c τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    potentialRate (centralMetric 1) (fun _ => c) τ y = n / (2 * τ) - n * (n - 1) := by
  rw [potentialRate, FlatMetric.laplacian_const, FlatMetric.gradient_const, map_zero,
    RoundSphere.scalarCurvature_eq]
  ring

/-- Value. Perelman's function vanishes for the Gaussian potential on flat space. -/
theorem perelmanHarnack_gaussian {τ : ℝ} (hτ : τ ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    perelmanHarnack (fun _ => innerSL ℝ) (fun x => ‖x‖ ^ 2 / (4 * τ)) τ y = 0 := by
  rw [perelmanHarnack, FlatMetric.laplacian_gaussian, FlatMetric.gradient_gaussian,
    FlatMetric.scalarCurvature_eq_zero, innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  refine mul_eq_zero_of_left ?_ _
  field_simp
  ring

/-- Value. For a constant potential on the unit sphere Perelman's function is
`(n (n - 1) τ + c - n) u` with the density `u = (4πτ)^(-n/2) e^(-c)`. -/
theorem perelmanHarnack_sphere (c τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    perelmanHarnack (centralMetric 1) (fun _ => c) τ y =
      (n * (n - 1) * τ + c - n) * ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-c)) := by
  rw [perelmanHarnack, FlatMetric.laplacian_const, FlatMetric.gradient_const, map_zero,
    RoundSphere.scalarCurvature_eq]
  ring

section ConjugateHeat

variable {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The Hessian of `c e^(-f)` is `c e^(-f) (df ⊗ df - ∇²f)`. -/
theorem hessian_exp_neg {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    hessian g (fun x => c * Real.exp (-f x)) y u v =
      c * Real.exp (-f y) * (fderiv ℝ f y u * fderiv ℝ f y v - hessian g f y u v) := by
  have h1 : fderiv ℝ (fun x => c * Real.exp (-f x)) =ᶠ[nhds y]
      fun z => (-(c * Real.exp (-f z))) • fderiv ℝ f z := by
    filter_upwards [hf.eventually (by simp)] with z hz
    have h := ((hz.differentiableAt (by simp)).hasFDerivAt.fun_neg.exp).const_mul c
    rw [h.fderiv]
    ext w
    simp
    ring
  have hf1 := (hf.differentiableAt (by simp)).hasFDerivAt
  have hf2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h2 : fderiv ℝ (fun z => (-(c * Real.exp (-f z))) • fderiv ℝ f z) y = _ :=
    (((hf1.fun_neg.exp).const_mul c).fun_neg.fun_smul hf2).fderiv
  rw [hessian, h1.fderiv_eq, h1.self_of_nhds, h2, hessian]
  simp
  ring

/-- The Laplacian of `c e^(-f)` is `c e^(-f) (|∇f|² - Δf)`. -/
theorem laplacian_exp_neg (hg : IsMetricOn g U) (hy : y ∈ U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffAt ℝ 2 f y) (c : ℝ) :
    laplacian g (fun x => c * Real.exp (-f x)) y =
      c * Real.exp (-f y) * (g y (gradient g f y) (gradient g f y) - laplacian g f y) := by
  have h1 : g y (gradient g f y) (gradient g f y) = ∑ i, ∑ j, (Matrix.of fun i j =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ i j *
        (fderiv ℝ f y (EuclideanSpace.single i 1) * fderiv ℝ f y (EuclideanSpace.single j 1)) := by
    rw [ScalarCurvatureSanity.metric_gradient hg hy]
    have h : fderiv ℝ f y (gradient g f y) =
        ∑ i, gradient g f y i * fderiv ℝ f y (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (gradient g f y)]
      simp [map_sum]
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ScalarCurvatureSanity.gradient_apply hg hy, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  simp only [laplacian, hessian_exp_neg hf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Property of the source. If the potential `f` has the rate `potentialRate` at the time `t`, for
the scale `τ = T - t`, then the density `u = (4πτ)^(-n/2) e^(-f)` satisfies the conjugate heat
equation `∂_t u = -Δu + R u`. -/
theorem hasDerivAt_density (hg : IsMetricOn g U) (hy : y ∈ U)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {T t : ℝ} (ht : t < T) (hf : ContDiffAt ℝ 2 (f t) y)
    (h : HasDerivAt (fun s => f s y) (potentialRate g (f t) (T - t) y) t) :
    let u := fun s x => (4 * Real.pi * (T - s)) ^ (-(n : ℝ) / 2) * Real.exp (-f s x)
    HasDerivAt (fun s => u s y) (-laplacian g (u t) y + scalarCurvature g y * u t y) t := by
  intro u
  have hτ : 0 < T - t := sub_pos.2 ht
  have h1 := ((((hasDerivAt_id' t).const_sub T).const_mul (4 * Real.pi)).rpow_const
    (p := -(n : ℝ) / 2) (Or.inl (by positivity))).mul (h.fun_neg.exp)
  have hu : u t y = (4 * Real.pi * (T - t)) ^ (-(n : ℝ) / 2) * Real.exp (-f t y) := rfl
  refine h1.congr_deriv ?_
  rw [laplacian_exp_neg hg hy hf, potentialRate, Real.rpow_sub_one (by positivity), hu]
  field_simp
  ring

end ConjugateHeat

end Published3.Riemannian.PerelmanPotentialSanity
