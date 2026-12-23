/-
Tests for the pull-back of a Riemannian metric.
-/
import Canon.Lemmas.Manifold.MetricPullback
import Canon.Published3.Riemannian.PullbackMetric
import Canon.Published3.Riemannian.RoundSphere
import Canon.Published3.Riemannian.TensorPullback
import Canon.Riemannian.Pinched
import Canon.Riemannian.Witnesses
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for pull-backs of metrics

* The inclusion of the unit sphere pulls the metric of the Euclidean space back to the round metric.
* Pulled back by the inverse of a chart, a metric is its expression in this chart; the identity
  changes nothing and compositions pull back one after the other.
* For a diffeomorphism it is the pull-back `Manifold.pullbackMetric`, and between coordinate spaces
  the pull-back of covariant tensors, in components.
* Values for linear maps, homotheties, polar coordinates of the plane, curves and constant maps.
* The pull-back is an inner product exactly where the derivative is injective.
-/

namespace Published3.Riemannian.PullbackMetricSanity

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle Set

section General

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace P] [ChartedSpace G P]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- Pulled back by the inverse of a chart, a metric is its coordinate expression in the chart. -/
theorem pullbackMetric_chart (e : OpenPartialHomeomorph M E) (y : E) :
    pullbackMetric g e.symm y =
      _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e y := rfl

/-- A diffeomorphism pulls a metric back to the metric for which it is an isometry. -/
theorem pullbackMetric_diffeomorph {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']
    [IsManifold 𝓘(ℝ, E) ∞ M'] (Φ : M' ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (y : M') :
    pullbackMetric (F := E) g Φ y = (Manifold.pullbackMetric Φ g).inner y := rfl

/-- The identity changes nothing. -/
theorem pullbackMetric_id (x : M) (u v : E) :
    pullbackMetric g id x u v = g.inner x (u : E) (v : E) := by
  change g.inner x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x v) = _
  rw [mfderiv_id]
  rfl

/-- Compositions pull back one after the other. -/
theorem pullbackMetric_comp {φ : N → M} {ψ : P → N} {y : P}
    (hφ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) φ (ψ y)) (hψ : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, F) ψ y)
    (u v : G) : pullbackMetric g (φ ∘ ψ) y u v =
      pullbackMetric (F := F) g φ (ψ y) (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) ψ y u)
        (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, F) ψ y v) := by
  change g.inner (φ (ψ y)) (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E) (φ ∘ ψ) y u)
    (mfderiv 𝓘(ℝ, G) 𝓘(ℝ, E) (φ ∘ ψ) y v) = _
  rw [mfderiv_comp y hφ hψ]
  rfl

/-- A constant map pulls every metric back to zero. -/
theorem pullbackMetric_const (x : M) (y : N) :
    (pullbackMetric g (fun _ => x) y : F →L[ℝ] F →L[ℝ] ℝ) = 0 := by
  ext u v
  change g.inner x (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun _ : N => x) y u)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun _ : N => x) y v) = 0
  rw [mfderiv_const]
  exact (congrArg (fun w => g.inner x w (0 : E)) rfl).trans (map_zero (g.inner x (0 : E)))

/-- The pull-back is positive definite exactly where the derivative of the map is injective. -/
theorem pullbackMetric_pos_iff (φ : N → M) (y : N) :
    (∀ v : F, v ≠ 0 → 0 < pullbackMetric g φ y v v) ↔
      Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ y) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    by_contra h0
    have h1 : pullbackMetric (F := F) g φ y v v = g.inner (φ y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ y v)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ y v) := rfl
    have h2 := h v h0
    rw [h1, hv, map_zero] at h2
    exact lt_irrefl _ h2
  · intro h v hv
    exact g.pos (φ y) _ fun h0 => hv (h v h0)

end General

section Coordinates

/-- Between coordinate spaces the components of the pull-back are those of the pull-back of a
covariant tensor field. -/
theorem pullbackMetric_single {n p : ℕ}
    (g : ContMDiffRiemannianMetric (𝓡 p) ∞ (EuclideanSpace ℝ (Fin p))
      (fun x : EuclideanSpace ℝ (Fin p) => TangentSpace (𝓡 p) x))
    (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (I : Fin 2 → Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    pullbackMetric g τ y (EuclideanSpace.single (I 0) (1 : ℝ) : EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single (I 1) (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
      tensorPullback τ (fun J z =>
        g.inner z (EuclideanSpace.single (J 0) (1 : ℝ) : EuclideanSpace ℝ (Fin p))
          (EuclideanSpace.single (J 1) (1 : ℝ) : EuclideanSpace ℝ (Fin p))) I y := by
  have hs (x : EuclideanSpace ℝ (Fin p)) : ∑ i, x i • EuclideanSpace.single i (1 : ℝ) = x := by
    ext k
    simp [Pi.single_apply]
  have hB (B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
      (u v : EuclideanSpace ℝ (Fin p)) : B u v = ∑ i, ∑ j,
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * (u i * v j) := by
    conv_lhs => rw [← hs u, ← hs v]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [tensorPullback, Fintype.sum_equiv (finTwoArrowEquiv (Fin p)) _
    (fun J => g.inner (τ y) (EuclideanSpace.single J.1 (1 : ℝ) : EuclideanSpace ℝ (Fin p))
      (EuclideanSpace.single J.2 (1 : ℝ) : EuclideanSpace ℝ (Fin p)) *
      (fderiv ℝ τ y (EuclideanSpace.single (I 0) 1) J.1 *
        fderiv ℝ τ y (EuclideanSpace.single (I 1) 1) J.2))
    (fun J => by rw [Fin.prod_univ_two]; rfl), Fintype.sum_prod_type]
  change g.inner (τ y) (mfderiv (𝓡 n) (𝓡 p) τ y (EuclideanSpace.single (I 0) (1 : ℝ)))
    (mfderiv (𝓡 n) (𝓡 p) τ y (EuclideanSpace.single (I 1) (1 : ℝ))) = _
  rw [mfderiv_eq_fderiv]
  exact hB (g.inner (τ y)) _ _

end Coordinates

section Flat

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The pull-back of the metric of a Euclidean space. -/
theorem pullbackMetric_flat (φ : F → E) (y u v : F) :
    pullbackMetric (_root_.Riemannian.flatMetric E) φ y u v =
      ⟪fderiv ℝ φ y u, fderiv ℝ φ y v⟫ := by
  change (_root_.Riemannian.flatMetric E).inner (φ y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ y u)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ y v) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- The inclusion of the unit sphere pulls the metric of the Euclidean space back to the round
metric. -/
theorem pullbackMetric_sphere (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    pullbackMetric (F := EuclideanSpace ℝ (Fin n))
      (_root_.Riemannian.flatMetric (EuclideanSpace ℝ (Fin (n + 1)))) Subtype.val x =
        (roundMetric n).inner x := rfl

/-- A homothety with factor `c` multiplies the metric by `c²`. -/
theorem pullbackMetric_homothety (c : ℝ) (y u v : E) :
    pullbackMetric (_root_.Riemannian.flatMetric E) (fun z => c • z) y u v = c ^ 2 * ⟪u, v⟫ := by
  have h : fderiv ℝ (fun z : E => c • z) y = c • ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id y).const_smul c).fderiv
  rw [pullbackMetric_flat, h]
  change ⟪c • u, c • v⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The pull-back by a curve is the square of its speed. -/
theorem pullbackMetric_curve (γ : ℝ → E) (t : ℝ) :
    pullbackMetric (_root_.Riemannian.flatMetric E) γ t (1 : ℝ) (1 : ℝ) = ‖deriv γ t‖ ^ 2 := by
  rw [pullbackMetric_flat, fderiv_apply_one_eq_deriv, real_inner_self_eq_norm_sq]

/-- In polar coordinates the metric of the plane is `dr² + r² dθ²`. -/
theorem pullbackMetric_polar (r θ a b a' b' : ℝ) :
    pullbackMetric (_root_.Riemannian.flatMetric ℂ)
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) (r, θ) (a, b) (a', b') =
      a * a' + r ^ 2 * (b * b') := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (r, θ) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, θ) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
  have h3 := (h1.fun_mul (h2.mul_const Complex.I).cexp).fderiv
  rw [pullbackMetric_flat, h3, Complex.inner]
  simp
  linear_combination (a * a' + r ^ 2 * (b * b')) * Real.sin_sq_add_cos_sq θ

end Flat

end Published3.Riemannian.PullbackMetricSanity
