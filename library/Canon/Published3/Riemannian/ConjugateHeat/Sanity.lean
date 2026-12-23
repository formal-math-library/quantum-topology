/-
Tests for the conjugate heat operator.
-/
import Canon.Lemmas.Links3.Riemannian.EuclideanOperators
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published3.Riemannian.ConjugateHeat
import Canon.Published3.Riemannian.LaplaceBeltrami.Sanity
import Canon.Published3.Riemannian.PerelmanPotential.Sanity

/-!
# Tests for the conjugate heat operator

It is conjugate to the heat operator, and in reversed time its equation is `∂_s u = Δu - R u`. For
the density `(4π(T - t))^(-n/2) e^(-f)` the equation is Perelman's equation for the potential `f`.
The Gaussian density on Euclidean space and the density that the expanding hyperbolic space carries
along are solutions.
-/

namespace Published3.Riemannian.ConjugateHeatSanity

open Bundle
open scoped Manifold ContDiff
open _root_.Riemannian (flatMetric hyperbolicMetric scaleMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {u φ : ℝ → M → ℝ} {t : ℝ} {x : M}

/-- In the reversed time `s = t₀ - t` the conjugate heat equation is `∂_s u = Δu - R u`. -/
theorem conjugateHeatOperator_eq_zero_iff (t₀ s : ℝ) :
    conjugateHeatOperator g u (t₀ - s) x = 0 ↔
      deriv (fun r => u (t₀ - r) x) s = laplaceBeltrami (g (t₀ - s)) (u (t₀ - s)) x -
        scalarCurvatureAt (g (t₀ - s)) x * u (t₀ - s) x := by
  rw [conjugateHeatOperator, deriv_comp_const_sub (f := fun r => u r x)]
  constructor <;> intro h <;> linarith

/-- The operator is conjugate to the heat operator: `(∂_t φ - Δφ) u - φ (-∂_t u - Δu + R u)` is the
rate `∂_t (φ u) - R φ u` of `φ u dV`, up to the divergence `φ Δu - u Δφ`. -/
theorem heat_mul_sub_mul_conjugateHeatOperator (hφ : DifferentiableAt ℝ (fun s => φ s x) t)
    (hu : DifferentiableAt ℝ (fun s => u s x) t) :
    (deriv (fun s => φ s x) t - laplaceBeltrami (g t) (φ t) x) * u t x -
        φ t x * conjugateHeatOperator g u t x =
      deriv (fun s => φ s x * u s x) t - scalarCurvatureAt (g t) x * (φ t x * u t x) +
        (φ t x * laplaceBeltrami (g t) (u t) x - u t x * laplaceBeltrami (g t) (φ t) x) := by
  rw [deriv_fun_mul hφ hu, conjugateHeatOperator]
  ring

/-- The Laplacian of `c e^(-f)` is `c e^(-f) (|∇f|² - Δf)`. -/
theorem laplaceBeltrami_exp_neg {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {f : M → ℝ} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f x)
    (c : ℝ) :
    laplaceBeltrami h (fun z => c * Real.exp (-f z)) x =
      c * Real.exp (-f x) * (gradientNormSqAt h f x - laplaceBeltrami h f x) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hs := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have hm := _root_.Riemannian.isMetricOn_chartMetric h hc
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hs
  have h1 := PerelmanPotentialSanity.laplacian_exp_neg hm hy
    (LaplaceBeltramiSanity.contDiffAt_chart (k := 2) hf hc hs) c
  rw [ScalarCurvatureSanity.metric_gradient hm hy, Function.comp_apply,
    (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv hs] at h1
  exact h1

/-- Perelman's equation for the potential: for `u = (4π(T - t))^(-n/2) e^(-f)` the operator gives
`(∂_t f + Δf - |∇f|² + R - n / (2(T - t))) u`. -/
theorem conjugateHeatOperator_potential {f : ℝ → M → ℝ} {T f' : ℝ} (ht : t < T)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 (f t) x) (hf' : HasDerivAt (fun s => f s x) f' t) :
    conjugateHeatOperator g
        (fun s z => (4 * Real.pi * (T - s)) ^ (-(n : ℝ) / 2) * Real.exp (-f s z)) t x =
      (f' + laplaceBeltrami (g t) (f t) x - gradientNormSqAt (g t) (f t) x +
          scalarCurvatureAt (g t) x - n / (2 * (T - t))) *
        ((4 * Real.pi * (T - t)) ^ (-(n : ℝ) / 2) * Real.exp (-f t x)) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have h1 : HasDerivAt
      (fun s => (4 * Real.pi * (T - s)) ^ (-(n : ℝ) / 2) * Real.exp (-f s x)) _ t :=
    ((((hasDerivAt_id' t).const_sub T).const_mul (4 * Real.pi)).rpow_const
      (p := -(n : ℝ) / 2) (Or.inl (by positivity))).mul (hf'.fun_neg.exp)
  rw [conjugateHeatOperator, h1.deriv, laplaceBeltrami_exp_neg hf,
    Real.rpow_sub_one (by positivity)]
  field_simp
  ring

/-- The Gaussian density `(4π(T - t))^(-n/2) e^(-|x|²/(4(T - t)))` on Euclidean space solves the
conjugate heat equation. -/
theorem conjugateHeatOperator_gaussian {T : ℝ} (ht : t < T) (x : EuclideanSpace ℝ (Fin n)) :
    conjugateHeatOperator (fun _ => flatMetric (EuclideanSpace ℝ (Fin n)))
      (fun s z => (4 * Real.pi * (T - s)) ^ (-(n : ℝ) / 2) *
        Real.exp (-(‖z‖ ^ 2 / (4 * (T - s))))) t x = 0 := by
  have hτ : T - t ≠ 0 := (sub_pos.2 ht).ne'
  have h1 := ((((hasDerivAt_id' t).const_sub T).const_mul 4).fun_inv
    (mul_ne_zero four_ne_zero hτ)).const_mul (‖x‖ ^ 2)
  have h2 : ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2 / (4 * (T - t)) :=
    (contDiff_norm_sq ℝ).div_const _
  rw [conjugateHeatOperator_potential (f := fun s z => ‖z‖ ^ 2 / (4 * (T - s))) ht
    h2.contMDiff.contMDiffAt (h1.congr_of_eventuallyEq (.of_forall fun s => div_eq_mul_inv _ _)),
    EuclideanOperators.gradientNormSqAt_gaussian, EuclideanOperators.scalarCurvatureAt_flat,
    EuclideanOperators.laplaceBeltrami_flat, FlatMetric.laplacian_gaussian]
  field_simp
  ring

/-- On the Euclidean line the function `t + x²` has the value `-1 - 2`. -/
theorem conjugateHeatOperator_line (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    conjugateHeatOperator (fun _ => flatMetric (EuclideanSpace ℝ (Fin 1))) (fun s z => s + z 0 ^ 2)
      t x = -3 := by
  rw [conjugateHeatOperator, EuclideanOperators.laplaceBeltrami_const_add_sq,
    EuclideanOperators.scalarCurvatureAt_flat]
  simp
  norm_num

/-- On hyperbolic three-space at rest the constant function `1` has the value `R = -6`. -/
theorem conjugateHeatOperator_const (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    conjugateHeatOperator (fun _ => hyperbolicMetric) (fun _ _ => 1) t x = -6 := by
  rw [conjugateHeatOperator, EuclideanOperators.laplaceBeltrami_const,
    EuclideanOperators.scalarCurvatureAt_hyperbolic]
  simp

/-- Under the Ricci flow `(1 + 4t) g` of hyperbolic three-space the volume grows like
`(1 + 4t)^(3/2)`, and the density `(1 + 4t)^(-3/2)` solves the conjugate heat equation. -/
theorem conjugateHeatOperator_hyperbolic (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 3)) :
    conjugateHeatOperator (fun s => scaleMetric hyperbolicMetric (1 + 4 * s))
      (fun s _ => (1 + 4 * s) ^ (-(3 / 2) : ℝ)) t x = 0 := by
  have hc : 0 < 1 + 4 * t := by positivity
  have h1 := (((hasDerivAt_id' t).const_mul 4).const_add 1).rpow_const (p := -(3 / 2))
    (Or.inl hc.ne')
  have h2 : scalarCurvatureAt (scaleMetric hyperbolicMetric (1 + 4 * t)) x =
      (1 + 4 * t)⁻¹ * scalarCurvatureAt hyperbolicMetric x := by
    have h3 := funext (_root_.Riemannian.chartMetric_scaleMetric (g := hyperbolicMetric) hc
      (chartAt (EuclideanSpace ℝ (Fin 3)) x))
    rw [scalarCurvatureAt, h3, ScalarCurvatureSanity.scalarCurvature_const_smul hc.ne',
      scalarCurvatureAt]
  rw [conjugateHeatOperator, h1.deriv, EuclideanOperators.laplaceBeltrami_const, h2,
    EuclideanOperators.scalarCurvatureAt_hyperbolic, Real.rpow_sub_one hc.ne']
  ring

end Published3.Riemannian.ConjugateHeatSanity
