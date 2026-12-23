/-
Tests for the gradient, the Ricci endomorphism and the scalar curvature.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Links3.Riemannian.HyperbolicProduct
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Published3.Riemannian.TwoTensor
import Canon.Riemannian.Ricci.Sanity
import Canon.Riemannian.Witnesses
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Tests for the gradient, the Ricci endomorphism and the scalar curvature

* The gradient is the only vector with `g(grad f, w) = df(w)`. For the Euclidean metric it is
  Mathlib's `gradient`; it scales inversely to the metric and is the same in all coordinates. On a
  Riemannian manifold it represents the differential as well, and in every chart it is the gradient
  of the function written in that chart.
* The Ricci endomorphism satisfies `g(Ric♯ v, w) = Ric(v, w)` and is self-adjoint. On a space of
  constant curvature `κ` it is `(n - 1) κ`; on the product of the hyperbolic plane and a line it
  has the eigenvalues `-1`, `-1`, `0`.
* The scalar curvature is the trace of the Ricci endomorphism, that is `∑ g^{il} R_{il}`. It is the
  same in all coordinates and scales inversely to the metric. It is `n (n - 1) κ` on a space of
  constant curvature `κ`, twice the sectional curvature on a surface, and `-2` on the product of
  the hyperbolic plane and a line.
-/

namespace Published3.Riemannian.ScalarCurvatureSanity

open Bundle
open scoped Manifold ContDiff
open _root_.Riemannian (IsMetricOn PullsBackNear ricci centralMetric warpedMetric stdBasis
  sectionalCurvature HasConstantCurvature)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {U U' : Set E} {y : E} {f : E → ℝ}

/-- The gradient represents the differential. -/
theorem metric_gradient [FiniteDimensional ℝ E] (hg : IsMetricOn g U) (hy : y ∈ U) (w : E) :
    g y (gradient g f y) w = fderiv ℝ f y w := by
  rw [gradient_eq_inverse, (hg.isInvertible hy).self_apply_inverse]

/-- Only the gradient represents the differential. -/
theorem gradient_unique [FiniteDimensional ℝ E] (hg : IsMetricOn g U) (hy : y ∈ U) {v : E}
    (hv : ∀ w, g y v w = fderiv ℝ f y w) : v = gradient g f y := by
  rw [gradient_eq_inverse, ← ContinuousLinearMap.ext hv, (hg.isInvertible hy).inverse_apply_self]

/-- For the Euclidean metric this is the gradient of Mathlib. -/
theorem gradient_euclidean [CompleteSpace E] (f : E → ℝ) (y : E) :
    gradient (fun _ => innerSL ℝ) f y = _root_.gradient f y := by
  have h : ∀ w, innerSL ℝ (_root_.gradient f y) w = fderiv ℝ f y w := fun w => by
    simp [_root_.gradient]
  have hinv : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).IsInvertible :=
    ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv, rfl⟩
  rw [gradient_eq_inverse, ← ContinuousLinearMap.ext h, hinv.inverse_apply_self]

/-- The gradient scales inversely to the metric. -/
theorem gradient_const_smul {c : ℝ} (hc : c ≠ 0) :
    gradient (fun z => c • g z) f y = c⁻¹ • gradient g f y := by
  rw [gradient_eq_inverse, gradient_eq_inverse,
    _root_.Riemannian.LeviCivita.inverse_const_smul hc, smul_apply]

/-- The gradient does not depend on the coordinates. -/
theorem gradient_pullback [FiniteDimensional ℝ E] {τ : E → E} (hg : IsMetricOn g U)
    (hg' : IsMetricOn g' U') (hy : y ∈ U) (hy' : τ y ∈ U') (hτ : DifferentiableAt ℝ τ y)
    (hp : PullsBackNear g g' τ y) (hf : DifferentiableAt ℝ f (τ y)) :
    fderiv ℝ τ y (gradient g (f ∘ τ) y) = gradient g' f (τ y) := by
  refine gradient_unique hg' hy' fun w => ?_
  obtain ⟨w, rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hg hy hp w
  rw [← hp.self_of_nhds, metric_gradient hg hy, fderiv_comp y hf hτ]
  rfl

end Gradient

variable {n : ℕ}
  {g g' : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U U' : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The components of a vector through its products with the standard basis. -/
theorem apply_eq_sum_inv (hg : IsMetricOn g U) (hy : y ∈ U) (X : EuclideanSpace ℝ (Fin n))
    (k : Fin n) :
    X k = ∑ l, (Matrix.of fun i j =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ k l *
        g y X (EuclideanSpace.single l 1) := by
  have h : ∀ l, g y X (EuclideanSpace.single l 1) =
      ∑ a, X a * g y (EuclideanSpace.single l 1) (EuclideanSpace.single a 1) := fun l => by
    rw [_root_.Riemannian.LeviCivita.apply_eq_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hg.symm]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm, ← Finset.mul_sum, hg.sum_inv_mul hy]

/-- In coordinates `∇^k f = ∑ g^{kl} ∂_l f`. -/
theorem gradient_apply (hg : IsMetricOn g U) (hy : y ∈ U) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin n) :
    gradient g f y k = ∑ l, (Matrix.of fun i j =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ k l *
        fderiv ℝ f y (EuclideanSpace.single l 1) := by
  simp only [apply_eq_sum_inv hg hy (gradient g f y) k, metric_gradient hg hy]

/-- The Ricci tensor of a metric is linear in its second argument. -/
theorem ricci_eq_sum (hg : IsMetricOn g U) (hy : y ∈ U) (v w : EuclideanSpace ℝ (Fin n)) :
    ricci g y v w = ∑ j, w j * ricci g y v (EuclideanSpace.single j 1) := by
  have h : ∀ w, ricci g y v w = ∑ i : Fin n,
      _root_.Riemannian.curvatureLM hg hy (EuclideanSpace.single i 1) v w i := fun _ => rfl
  rw [h]
  conv_lhs => rw [← _root_.Riemannian.LeviCivita.sum_smul_single w]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h]

/-- The Ricci endomorphism represents the Ricci tensor. -/
theorem metric_ricciEndomorphism (hg : IsMetricOn g U) (hy : y ∈ U)
    (v w : EuclideanSpace ℝ (Fin n)) : g y (ricciEndomorphism g y v) w = ricci g y v w := by
  rw [ricciEndomorphism, (hg.isInvertible hy).self_apply_inverse, ricci_eq_sum hg hy]
  simp [mul_comm]

/-- The Ricci endomorphism is self-adjoint. -/
theorem ricciEndomorphism_symm (hg : IsMetricOn g U) (hy : y ∈ U)
    (v w : EuclideanSpace ℝ (Fin n)) :
    g y (ricciEndomorphism g y v) w = g y v (ricciEndomorphism g y w) := by
  rw [hg.symm y v, metric_ricciEndomorphism hg hy, metric_ricciEndomorphism hg hy,
    _root_.Riemannian.RicciSanity.ricci_symm hg hy]

/-- In coordinates `R_i^k = ∑ g^{kl} R_{il}`. -/
theorem ricciEndomorphism_apply (hg : IsMetricOn g U) (hy : y ∈ U)
    (v : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ricciEndomorphism g y v k = ∑ l, (Matrix.of fun i j =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ k l *
        ricci g y v (EuclideanSpace.single l 1) := by
  simp only [apply_eq_sum_inv hg hy (ricciEndomorphism g y v) k, metric_ricciEndomorphism hg hy]

/-- The components of the Ricci endomorphism are those of the Ricci tensor with an index raised. -/
theorem ricciEndomorphism_eq_sum_ricciComponents (hg : IsMetricOn g U) (hy : y ∈ U) (i k : Fin n) :
    ricciEndomorphism g y (EuclideanSpace.single i 1) k =
      ∑ l, inverseMetric g y k l * ricciComponents g ![i, l] y :=
  ricciEndomorphism_apply hg hy _ k

/-- Constant curvature `κ` gives `Ric♯ = (n - 1) κ`. -/
theorem ricciEndomorphism_of_constant (hg : IsMetricOn g U) (hy : y ∈ U) {κ : ℝ}
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ)
    (v : EuclideanSpace ℝ (Fin n)) : ricciEndomorphism g y v = ((n - 1) * κ) • v := by
  ext k
  rw [ricciEndomorphism_apply hg hy, apply_eq_sum_inv hg hy (((n - 1) * κ) • v)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hg.ricci_eq hy hK, map_smul, smul_apply, smul_eq_mul]

/-- In coordinates `R = ∑ g^{il} R_{il}`. -/
theorem scalarCurvature_eq_sum (hg : IsMetricOn g U) (hy : y ∈ U) :
    scalarCurvature g y = ∑ i, ∑ l, (Matrix.of fun i j =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ i l *
        ricci g y (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) :=
  Finset.sum_congr rfl fun i _ => ricciEndomorphism_apply hg hy _ i

/-- Constant curvature `κ` gives `R = n (n - 1) κ`. -/
theorem scalarCurvature_of_constant (hg : IsMetricOn g U) (hy : y ∈ U) {κ : ℝ}
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ) :
    scalarCurvature g y = n * (n - 1) * κ := by
  simp [scalarCurvature, ricciEndomorphism_of_constant hg hy hK]
  ring

/-- The scalar curvature is the trace of the linear map that represents the Ricci tensor. -/
theorem scalarCurvature_eq_trace (hg : IsMetricOn g U) (hy : y ∈ U)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ v w, g y (L v) w = ricci g y v w) :
    scalarCurvature g y = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) L := by
  have h : ∀ v, ricciEndomorphism g y v = L v := fun v => by
    rw [← (hg.isInvertible hy).inverse_apply_self (L v),
      ← (hg.isInvertible hy).inverse_apply_self (ricciEndomorphism g y v)]
    exact congrArg _ (ContinuousLinearMap.ext fun w => by rw [metric_ricciEndomorphism hg hy, hL])
  rw [LinearMap.trace_eq_matrix_trace ℝ (stdBasis n)]
  simp [scalarCurvature, h, Matrix.trace, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

/-- There is a linear map that represents the Ricci tensor. -/
theorem exists_linearMap (hg : IsMetricOn g U) (hy : y ∈ U) :
    ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v, L v = ricciEndomorphism g y v := by
  have h : ∀ v, ∃ φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∀ w, φ w = ricci g y w v := fun v =>
    ⟨g y (ricciEndomorphism g y v), fun w => by
      rw [metric_ricciEndomorphism hg hy, _root_.Riemannian.RicciSanity.ricci_symm hg hy]⟩
  have hinj := (hg.isInvertible hy).injective
  refine ⟨⟨⟨ricciEndomorphism g y, fun v w => hinj (ContinuousLinearMap.ext fun t => ?_)⟩,
    fun c v => hinj (ContinuousLinearMap.ext fun t => ?_)⟩, fun _ => rfl⟩
  · obtain ⟨φ, hφ⟩ := h t
    simp [metric_ricciEndomorphism hg hy, ← hφ]
  · obtain ⟨φ, hφ⟩ := h t
    simp [metric_ricciEndomorphism hg hy, ← hφ]

/-- The scalar curvature does not depend on the coordinates. -/
theorem scalarCurvature_pullback
    {τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : IsMetricOn g U) (hg' : IsMetricOn g' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear g g' τ y) :
    scalarCurvature g' (τ y) = scalarCurvature g y := by
  obtain ⟨L, hL⟩ := exists_linearMap hg hy
  let e := LinearEquiv.ofBijective (fderiv ℝ τ y).toLinearMap
    ⟨_root_.Riemannian.injective_fderiv_of_pullsBack hg hy hp,
      _root_.Riemannian.surjective_fderiv_of_pullsBack hg hy hp⟩
  rw [scalarCurvature_eq_trace hg hy L fun v w => by rw [hL, metric_ricciEndomorphism hg hy],
    scalarCurvature_eq_trace hg' hy' (e.conj L) fun v w => ?_, LinearMap.trace_conj']
  obtain ⟨v, rfl⟩ := e.surjective v
  obtain ⟨w, rfl⟩ := e.surjective w
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (hp.self_of_nhds _ _).symm.trans (((congrArg (g y · w) (hL v)).trans
    (metric_ricciEndomorphism hg hy v w)).trans
      (_root_.Riemannian.ricci_pullback hg hg' hy hy' hτ hp v w).symm)

/-- The scalar curvature scales inversely to the metric. -/
theorem scalarCurvature_const_smul {c : ℝ} (hc : c ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    scalarCurvature (fun z => c • g z) y = c⁻¹ * scalarCurvature g y := by
  simp only [scalarCurvature, ricciEndomorphism,
    _root_.Riemannian.RicciSanity.ricci_const_smul hc,
    _root_.Riemannian.LeviCivita.inverse_const_smul hc, smul_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- On a surface all planes at a point have the same sectional curvature. -/
theorem sectionalCurvature_surface {g : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)} (hg : IsMetricOn g U)
    (hy : y ∈ U) {u v : EuclideanSpace ℝ (Fin 2)} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature g y u v =
      sectionalCurvature g y (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  set e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1 with he
  have hs : ∀ x : EuclideanSpace ℝ (Fin 2), x = x 0 • e 0 + x 1 • e 1 := fun x => by
    conv_lhs => rw [← _root_.Riemannian.LeviCivita.sum_smul_single x]
    simp [he, Fin.sum_univ_two]
  set R := _root_.Riemannian.curvatureLM hg hy with hR
  have hanti : ∀ a b c, R a b c = -R b a c := fun a b c => by
    simp only [hR, _root_.Riemannian.curvatureLM_apply, hg.curvature_eq hy]
    abel
  have hself : ∀ a c, R a a c = 0 := fun a c => by
    simp only [hR, _root_.Riemannian.curvatureLM_apply, hg.curvature_eq hy]
    abel
  have hskew : ∀ a b c, g y (R a b c) c = 0 := fun a b c =>
    self_eq_neg.1 (hg.apply_curvature_swap hy a b c c)
  have hsw : g y (R (e 0) (e 1) (e 1)) (e 0) = -g y (R (e 0) (e 1) (e 0)) (e 1) :=
    hg.apply_curvature_swap hy _ _ _ _
  have hnum : g y (R u v u) v =
      (u 0 * v 1 - u 1 * v 0) ^ 2 * g y (R (e 0) (e 1) (e 0)) (e 1) := by
    conv_lhs => rw [hs u, hs v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hself,
      hanti (e 1) (e 0), add_apply, smul_apply, smul_eq_mul, hskew, hsw, smul_zero, smul_neg,
      map_neg, map_zero, neg_apply, zero_apply]
    ring
  have hden : g y u u * g y v v - g y u v ^ 2 = (u 0 * v 1 - u 1 * v 0) ^ 2 *
      (g y (e 0) (e 0) * g y (e 1) (e 1) - g y (e 0) (e 1) ^ 2) := by
    conv_lhs => rw [hs u, hs v]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg.symm y (e 1) (e 0)]
    ring
  have hd : (u 0 * v 1 - u 1 * v 0) ^ 2 ≠ 0 := fun h0 =>
    (_root_.Riemannian.gram_pos _ (hg.symm y) (hg.pos y hy) huv).ne' (by rw [hden, h0, zero_mul])
  refine (congrArg₂ (fun a b => -a / b) hnum hden).trans ?_
  rw [neg_mul_eq_mul_neg, mul_div_mul_left _ _ hd]
  rfl

/-- The scalar curvature of a surface is twice its sectional curvature. -/
theorem scalarCurvature_surface {g : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)} (hg : IsMetricOn g U)
    (hy : y ∈ U) {u v : EuclideanSpace ℝ (Fin 2)} (huv : LinearIndependent ℝ ![u, v]) :
    scalarCurvature g y = 2 * sectionalCurvature g y u v := by
  rw [scalarCurvature_of_constant hg hy fun a b hab =>
    (sectionalCurvature_surface hg hy hab).trans (sectionalCurvature_surface hg hy huv).symm]
  norm_num

/-- The unit sphere of dimension `n`, in central coordinates, has scalar curvature `n (n - 1)`. -/
theorem scalarCurvature_sphere (y : EuclideanSpace ℝ (Fin n)) :
    scalarCurvature (centralMetric 1) y = n * (n - 1) := by
  have hm : IsMetricOn (centralMetric (E := EuclideanSpace ℝ (Fin n)) 1) Set.univ :=
    ⟨isOpen_univ, fun z _ =>
      (_root_.Riemannian.contDiffAt_centralMetric (by positivity)).contDiffWithinAt,
      _root_.Riemannian.centralMetric_symm 1,
      fun z _ u hu => _root_.Riemannian.centralMetric_pos (by positivity) hu⟩
  rw [scalarCurvature_of_constant hm (Set.mem_univ y) fun a b hab =>
    _root_.Riemannian.sectionalCurvature_centralMetric (by positivity) hab, mul_one]

/-- Hyperbolic space of dimension `n`, in the Klein ball, has scalar curvature `-n (n - 1)`. -/
theorem scalarCurvature_hyperbolic {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    scalarCurvature (centralMetric (-1)) y = -(n * (n - 1)) := by
  have hpos : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 → 0 < 1 + (-1 : ℝ) * ‖z‖ ^ 2 :=
    fun z hz => by nlinarith [norm_nonneg z]
  have hm : IsMetricOn (centralMetric (E := EuclideanSpace ℝ (Fin n)) (-1)) (Metric.ball 0 1) :=
    ⟨Metric.isOpen_ball, fun z hz => (_root_.Riemannian.contDiffAt_centralMetric
      (hpos z (mem_ball_zero_iff.1 hz)).ne').contDiffWithinAt,
      _root_.Riemannian.centralMetric_symm (-1),
      fun z hz u hu => _root_.Riemannian.centralMetric_pos (hpos z (mem_ball_zero_iff.1 hz)) hu⟩
  rw [scalarCurvature_of_constant hm (mem_ball_zero_iff.2 hy) fun a b hab =>
    _root_.Riemannian.sectionalCurvature_centralMetric (hpos y hy) hab]
  ring

/-- For the metric `dr² + e^{2r} dμ² + dλ²` the gradient of the coordinate `μ` is `e^{-2r} ∂_μ`. -/
theorem gradient_product (y : EuclideanSpace ℝ (Fin 3)) :
    gradient (warpedMetric Real.exp fun _ => 1) (fun z => z 1) y =
      (Real.exp (y 0) ^ 2)⁻¹ • EuclideanSpace.single 1 1 := by
  have hd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => z 1) y = EuclideanSpace.proj 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).fderiv
  refine (gradient_unique HyperbolicProduct.isMetricOn (Set.mem_univ y) fun w => ?_).symm
  simp [hd, _root_.Riemannian.warpedMetric_apply]

/-- The Ricci endomorphism of the product of the hyperbolic plane and a line is `-1` along the
plane and `0` along the line. -/
theorem ricciEndomorphism_product (y v : EuclideanSpace ℝ (Fin 3)) :
    ricciEndomorphism (warpedMetric Real.exp fun _ => 1) y v =
      -(v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1) := by
  refine (HyperbolicProduct.isMetricOn.isInvertible (Set.mem_univ y)).injective
    (ContinuousLinearMap.ext fun w => ?_)
  rw [metric_ricciEndomorphism HyperbolicProduct.isMetricOn (Set.mem_univ y),
    HyperbolicProduct.ricci_apply]
  simp [_root_.Riemannian.warpedMetric_apply]
  ring

/-- The product of the hyperbolic plane and a line has scalar curvature `-2`. -/
theorem scalarCurvature_product (y : EuclideanSpace ℝ (Fin 3)) :
    scalarCurvature (warpedMetric Real.exp fun _ => 1) y = -2 := by
  simp [scalarCurvature, ricciEndomorphism_product, Fin.sum_univ_three]
  norm_num

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The inner product on a tangent space identifies it with its dual. -/
theorem isInvertible_inner (x : M) :
    ContinuousLinearMap.IsInvertible
      (h.inner x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  have := (_root_.Riemannian.isMetricOn_chartMetric h (chart_mem_atlas _ x)).isInvertible
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))
  rwa [_root_.Riemannian.LocalModels.chartMetric_chartAt] at this

/-- On a Riemannian manifold the gradient represents the differential. -/
theorem inner_gradient (f : M → ℝ) (x : M) (w : TangentSpace (𝓡 n) x) :
    h.inner x (gradient (E := EuclideanSpace ℝ (Fin n)) h.inner f x) w =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x w :=
  congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L w)
    ((isInvertible_inner (h := h) x).self_apply_inverse _)

/-- In every chart of the atlas the gradient on a Riemannian manifold is the gradient of the
function written in the chart, for the metric written in the chart. -/
theorem mfderiv_gradient {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    mfderiv (𝓡 n) (𝓡 n) e x (gradient (E := EuclideanSpace ℝ (Fin n)) h.inner f x) =
      gradient (chartMetric h.inner e) (f ∘ e.symm) (e x) := by
  have hd := mdifferentiable_of_mem_atlas (I := 𝓡 n) he
  have hl := e.left_inv hx
  have hp : ∀ p : M, p = x → ∀ v : EuclideanSpace ℝ (Fin n),
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v =
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v := by
    rintro _ rfl _
    rfl
  refine gradient_unique (_root_.Riemannian.isMetricOn_chartMetric h he) (e.map_source hx)
    fun w => ?_
  rw [← mfderiv_eq_fderiv, mfderiv_comp_of_eq hf (hd.mdifferentiableAt_symm (e.map_source hx)) hl]
  have hw := (hd.mfderiv hx).apply_symm_apply w
  conv_lhs => rw [← hw]
  exact (_root_.Riemannian.chartMetric_apply_mfderiv h he hx _ _).trans
    ((inner_gradient f x _).trans (hp _ hl _))

/-- Every chart of the atlas gives the same scalar curvature at a point. -/
theorem scalarCurvatureAt_chart_independent
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ e.source) :
    scalarCurvatureAt h x = scalarCurvature (chartMetric h.inner e) (e x) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  obtain ⟨h0, -⟩ := _root_.Riemannian.transition_chartAt he hx
  have := scalarCurvature_pullback (_root_.Riemannian.isMetricOn_chartMetric h hc)
    (_root_.Riemannian.isMetricOn_chartMetric h he) hy (by rw [h0]; exact e.map_source hx)
    ((_root_.Riemannian.contDiffAt_transition hc he hy (by rw [hl]; exact hx)).of_le
      (WithTop.coe_le_coe.2 le_top))
    (_root_.Riemannian.pullsBackNear_chartMetric h hc he hy (by rw [hl]; exact hx))
  rw [h0] at this
  exact this.symm

/-- Constant curvature `κ` gives scalar curvature `n (n - 1) κ`. -/
theorem scalarCurvatureAt_of_constant {κ : ℝ} (hκ : HasConstantCurvature h κ) (x : M) :
    scalarCurvatureAt h x = n * (n - 1) * κ :=
  scalarCurvature_of_constant (_root_.Riemannian.isMetricOn_chartMetric h (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) (hκ.at_chartAt x)

/-- Projective space with the metric of the round sphere has scalar curvature `n (n - 1)`. -/
theorem scalarCurvatureAt_projective (n : ℕ) (x : FinRealProjectiveSpace n) :
    scalarCurvatureAt (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_elliptic (n := n))) x = n * (n - 1) := by
  have h : HasConstantCurvature (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_elliptic (n := n))) 1 := fun e he y hy u v huv => by
    rw [(_root_.SpaceForm.isLocalMetric_elliptic (n := n)).sectionalCurvature_chartMetric he hy]
    exact _root_.Riemannian.sectionalCurvature_centralMetric (by positivity) huv
  rw [scalarCurvatureAt_of_constant h, mul_one]

end Manifold

end Published3.Riemannian.ScalarCurvatureSanity
