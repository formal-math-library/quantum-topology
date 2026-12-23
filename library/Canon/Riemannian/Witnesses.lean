/-
Witnesses for the tests of Christoffel symbols, sectional curvature, complete metrics and
complete metrics with prescribed curvatures.
-/
import Canon.Lemmas.Riemannian.HyperbolicComplete
import Canon.Lemmas.Riemannian.Warped
import Canon.Riemannian.Complete
import Canon.Riemannian.Curvature
import Canon.Riemannian.Pinched
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Witnesses for the tests of the Riemannian notions

Curvature in coordinates:

* `Riemannian.Constant`: a constant metric has vanishing Christoffel symbols and is flat.
* `Riemannian.LeviCivita`: the Christoffel symbols of a symmetric invertible metric are symmetric
  and compatible with the metric, and are the only such symbols; the index formula on `ℝⁿ`;
  multiplying the metric by a constant.
* `Riemannian.IsWarped f h g`: the family `g` of bilinear forms is the metric
  `dr² + f(r)² dμ² + h(r)² dλ²` of Purcell, Lemma 13.8; `Riemannian.Warped` holds the closed
  forms of its Christoffel symbols, curvature tensor and sectional curvatures, the convex
  combination property, and the cases of constant curvature: `f = a eʳ`, `h = b eʳ` and
  `f = a sinh r`, `h = b cosh r` (hyperbolic space), `f = sin r`, `h = cos r` (the round sphere)
  and `f = r`, `h = 1` (flat space).

Complete metrics:

* `Riemannian.IsComplete.iff_tendsto`, `Riemannian.IsComplete.of_compactSpace`: on a regular
  manifold the metric is complete exactly when its Cauchy sequences converge in the topology of
  the manifold; every metric on a compact Hausdorff manifold is complete.
* `Riemannian.IsComplete.iff_completeSpace`: for a Riemannian manifold in the sense of Mathlib
  (`IsRiemannianManifold`), the metric is complete exactly when the space is a complete metric
  space; `Riemannian.IsComplete.flatMetric_iff` and `Riemannian.IsComplete.inner_iff` are the
  case of an inner product space.
* `Riemannian.isComplete_hyperbolicMetric`, `Riemannian.not_isComplete_expMetric`: hyperbolic
  three-space is complete, and the metric `e^{-2x} dx²` on the line is not.

Complete metrics with prescribed curvatures:

* `Riemannian.Pinched.admits_flat`: Euclidean space `ℝⁿ` with its flat metric, curvatures in `{0}`.
* `Riemannian.Pinched.admits_line_empty`: in dimension one there are no planes.
* `Riemannian.Pinched.not_admits_empty`, `Riemannian.Pinched.not_admits_of_finite`: no curvature
  lies in the empty set, and a finite space is not a manifold of positive dimension.
* `Riemannian.Pinched.admits_of_warped`: a complete metric `dr² + f(r)² dμ² + h(r)² dλ²` on `ℝ³`
  is a witness for every convex set that contains the values of `-f''/f`, `-h''/h`, `-f'h'/(fh)`.
* `Riemannian.Transport`: the atlas and the metric of a manifold read on a homeomorphic space,
  and `Riemannian.Pinched.admits_of_homeomorph`: the notion passes to homeomorphic spaces.
* `Riemannian.Pinched.admits_zero_iff`: in dimension zero the spaces that admit a complete
  metric are the countable discrete spaces.
* `Riemannian.Pinched.chartMetric_refl`, `Riemannian.Pinched.chartMetric_two_smul`: the coordinate
  expression of a metric in the identity chart and in the chart `x ↦ 2 x` of the line.
* `Riemannian.Pinched.hyperbolicMetric`, `Riemannian.Pinched.admits_hyperbolic`: hyperbolic
  three-space, the metric `dr² + e^{2r} (dμ² + dλ²)` on `ℝ³`, is a complete smooth Riemannian
  metric with all sectional curvatures `-1`; `Riemannian.Pinched.admits_of_coordinates` is the
  general case of a metric on `ℝⁿ` given in coordinates.
-/

namespace Riemannian

section ConstantMetrics

namespace Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constant metric has vanishing Christoffel symbols. -/
theorem christoffel_eq_zero (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    christoffel (fun _ => B) y u v = 0 := by
  simp [christoffel, christoffelLower]

/-- The curvature tensor of a constant metric vanishes. -/
theorem curvature_eq_zero (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    curvature (fun _ => B) y u v w = 0 := by
  simp [curvature, christoffel_eq_zero]

/-- A constant metric is flat. -/
theorem sectionalCurvature_eq_zero (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    sectionalCurvature (fun _ => B) y u v = 0 := by
  simp [sectionalCurvature, curvature_eq_zero]

end Constant

end ConstantMetrics

section LeviCivitaProperty

namespace LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}

/-- The derivative of the composition of a differentiable map with a continuous linear form. -/
theorem fderiv_clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G}
    (hd : DifferentiableAt ℝ F y) (L : G →L[ℝ] ℝ) (w : E) :
    fderiv ℝ (fun z => L (F z)) y w = L (fderiv ℝ F y w) :=
  congrArg (fun M : E →L[ℝ] ℝ => M w) (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv

/-- The derivative of a component `z ↦ g z a b` of a differentiable family of bilinear forms. -/
theorem fderiv_apply_apply (hd : DifferentiableAt ℝ g y) (w a b : E) :
    fderiv ℝ (fun z => g z a b) y w = fderiv ℝ g y w a b := by
  have h := fderiv_clm_comp (G := E →L[ℝ] E →L[ℝ] ℝ) (F := g) hd
    ((ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)) w
  exact h

/-- The derivative of a family of symmetric bilinear forms is symmetric. -/
theorem fderiv_symm (hg : ∀ z u v, g z u v = g z v u) (y w u v : E) :
    fderiv ℝ g y w u v = fderiv ℝ g y w v u := by
  by_cases hd : DifferentiableAt ℝ g y
  · rw [← fderiv_apply_apply hd, ← fderiv_apply_apply hd]
    exact congrArg (fun F : E → ℝ => fderiv ℝ F y w) (funext fun z => hg z u v)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- The value of the Christoffel symbols of the first kind. -/
theorem christoffelLower_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    christoffelLower g y u v w =
      (fderiv ℝ g y u v w + fderiv ℝ g y v u w - fderiv ℝ g y w u v) / 2 := by
  simp [christoffelLower]
  ring

/-- Lowering the index of the Christoffel symbols gives the Koszul combination of the derivatives
of the metric. -/
theorem apply_christoffel (hy : (g y).IsInvertible) (u v w : E) :
    g y (christoffel g y u v) w =
      (fderiv ℝ g y u v w + fderiv ℝ g y v u w - fderiv ℝ g y w u v) / 2 := by
  rw [christoffel, hy.self_apply_inverse, christoffelLower_apply]

/-- The Christoffel symbols of a family of symmetric bilinear forms are symmetric. -/
theorem christoffel_symm (hg : ∀ z u v, g z u v = g z v u) (y u v : E) :
    christoffel g y u v = christoffel g y v u := by
  have h : christoffelLower g y u v = christoffelLower g y v u := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [christoffelLower_apply, christoffelLower_apply, fderiv_symm hg y w u v]
    ring
  rw [christoffel, christoffel, h]

/-- The Christoffel symbols are compatible with the metric: `∂_w g(u, v) = g(Γ(w, u), v) +
g(u, Γ(w, v))`. -/
theorem christoffel_compatible (hg : ∀ z u v, g z u v = g z v u) (hy : (g y).IsInvertible)
    (w u v : E) :
    fderiv ℝ g y w u v = g y (christoffel g y w u) v + g y u (christoffel g y w v) := by
  rw [hg y u, apply_christoffel hy, apply_christoffel hy, fderiv_symm hg y u w v,
    fderiv_symm hg y v w u, fderiv_symm hg y w v u]
  ring

/-- The Christoffel symbols are the only symmetric symbols compatible with the metric. -/
theorem christoffel_unique (hg : ∀ z u v, g z u v = g z v u) (hy : (g y).IsInvertible)
    {Γ : E → E → E} (hΓ : ∀ u v, Γ u v = Γ v u)
    (hc : ∀ w u v, fderiv ℝ g y w u v = g y (Γ w u) v + g y u (Γ w v)) (u v : E) :
    Γ u v = christoffel g y u v := by
  symm
  rw [christoffel, hy.inverse_apply_eq]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [christoffelLower_apply, hc u v w, hc v u w, hc w u v, hΓ v u, hΓ w u, hΓ w v,
    hg y v (Γ u w), hg y u (Γ v w)]
  ring

/-- At a point where the metric is not invertible the Christoffel symbols are `0`. -/
theorem christoffel_of_not_isInvertible (hy : ¬ (g y).IsInvertible) (u v : E) :
    christoffel g y u v = 0 := by
  simp [christoffel, ContinuousLinearMap.inverse_of_not_isInvertible hy]

/-- The derivative of a constant multiple, for a non-zero constant. -/
theorem fderiv_const_smul' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (c : ℝ)
    (F : E → G) (y : E) : fderiv ℝ (fun z => c • F z) y = c • fderiv ℝ F y :=
  congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := F) c) y

/-- The inverse of a non-zero multiple of a continuous linear map. -/
theorem inverse_const_smul {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {c : ℝ} (hc : c ≠ 0) (B : F →L[ℝ] G) :
    ContinuousLinearMap.inverse (c • B) = c⁻¹ • ContinuousLinearMap.inverse B := by
  by_cases hB : B.IsInvertible
  · refine ContinuousLinearMap.inverse_eq ?_ ?_
    · refine ContinuousLinearMap.ext fun x => ?_
      simp [hB.self_apply_inverse, smul_smul, hc]
    · refine ContinuousLinearMap.ext fun x => ?_
      simp [hB.inverse_apply_self, smul_smul, hc]
  · have hcB : ¬ (c • B).IsInvertible := by
      intro hcB
      refine hB (ContinuousLinearMap.IsInvertible.of_inverse
        (g := c • ContinuousLinearMap.inverse (c • B)) ?_ ?_)
      · refine ContinuousLinearMap.ext fun x => ?_
        have h := hcB.self_apply_inverse x
        simpa [smul_smul] using h
      · refine ContinuousLinearMap.ext fun x => ?_
        have h := hcB.inverse_apply_self x
        simpa [smul_smul] using h
    rw [ContinuousLinearMap.inverse_of_not_isInvertible hB,
      ContinuousLinearMap.inverse_of_not_isInvertible hcB, smul_zero]

/-- Multiplying the metric by a non-zero constant does not change the Christoffel symbols. -/
theorem christoffel_const_smul {c : ℝ} (hc : c ≠ 0) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    christoffel (fun z => c • g z) y u v = christoffel g y u v := by
  have h : christoffelLower (fun z => c • g z) y u v = c • christoffelLower g y u v := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [smul_apply, christoffelLower_apply, christoffelLower_apply,
      fderiv_const_smul' c g y]
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [christoffel, christoffel, h, inverse_const_smul hc]
  simp [smul_smul, hc]

/-- Multiplying the metric by a non-zero constant does not change the curvature tensor. -/
theorem curvature_const_smul {c : ℝ} (hc : c ≠ 0) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    curvature (fun z => c • g z) y u v w = curvature g y u v w := by
  have h : christoffel (fun z => c • g z) = christoffel g := by
    funext z a b
    exact christoffel_const_smul hc g z a b
  rw [curvature, h, curvature]

/-- Multiplying the metric by a non-zero constant `c` multiplies the sectional curvatures by
`c⁻¹`. -/
theorem sectionalCurvature_const_smul {c : ℝ} (hc : c ≠ 0) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (y u v : E) :
    sectionalCurvature (fun z => c • g z) y u v = c⁻¹ * sectionalCurvature g y u v := by
  rw [sectionalCurvature, curvature_const_smul hc, sectionalCurvature]
  simp only [smul_apply, smul_eq_mul]
  field_simp

/-- The sectional curvature is `0` on a pair of proportional vectors. -/
theorem sectionalCurvature_smul_right (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u : E) (c : ℝ) :
    sectionalCurvature g y u (c • u) = 0 := by
  have h : g y u u * g y (c • u) (c • u) - g y u (c • u) ^ 2 = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [sectionalCurvature, h, div_zero]

section Coordinates

variable {n : ℕ}

/-- A vector of `ℝⁿ` is the sum of its coordinates times the standard basis vectors. -/
theorem sum_smul_single (x : EuclideanSpace ℝ (Fin n)) :
    ∑ m, x m • EuclideanSpace.single m (1 : ℝ) = x := by
  ext k
  simp [Pi.single_apply]

/-- A bilinear form on `ℝⁿ` in terms of the coordinates of its first argument. -/
theorem apply_eq_sum (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    B x z = ∑ m, x m * B (EuclideanSpace.single m 1) z := by
  conv_lhs => rw [← sum_smul_single x]
  simp [map_sum]

/-- A bilinear form on `ℝⁿ` whose matrix in the standard basis has non-zero determinant is
invertible, as a map to the dual space. -/
theorem isInvertible_of_det_ne_zero
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : (Matrix.of fun i j =>
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0) :
    B.IsInvertible := by
  have hinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : Matrix.vecMul x.ofLp (Matrix.of fun i j =>
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 0 := by
      funext l
      have h := apply_eq_sum B x (EuclideanSpace.single l 1)
      rw [hx] at h
      simpa [Matrix.vecMul, dotProduct] using h.symm
    have h2 := Matrix.eq_zero_of_vecMul_eq_zero hB h1
    ext k
    simpa using congrFun h2 k
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := EuclideanSpace ℝ (Fin n))).symm
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.toLinearMap) hfin).mp hinj
  exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- The inverse of a bilinear form on `ℝⁿ` through the inverse of its matrix. -/
theorem inverse_apply_eq_sum
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : (Matrix.of fun i j =>
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0)
    (φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (k : Fin n) :
    ContinuousLinearMap.inverse B φ k = ∑ l, φ (EuclideanSpace.single l 1) *
      (Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ l k := by
  have hinv := isInvertible_of_det_ne_zero B hB
  have hφ : ∀ l, φ (EuclideanSpace.single l 1) =
      Matrix.vecMul (ContinuousLinearMap.inverse B φ).ofLp
        (Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) l := by
    intro l
    conv_lhs => rw [← hinv.self_apply_inverse φ, apply_eq_sum]
    simp [Matrix.vecMul, dotProduct]
  have h := congrFun (Matrix.vecMul_vecMul (ContinuousLinearMap.inverse B φ).ofLp
    (Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹) k
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), Matrix.vecMul_one] at h
  rw [← h]
  simp only [hφ]
  rfl

/-- The Christoffel symbols in coordinates: `Γ^k_{ij} = ∑_l Γ_{ijl} g^{lk}` with
`Γ_{ijl} = ½ (∂_i g_{jl} + ∂_j g_{il} − ∂_l g_{ij})`, where `g_{ij}` are the components of the
metric in the standard basis and `g^{lk}` those of the inverse matrix. -/
theorem christoffel_single_apply
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hd : DifferentiableAt ℝ g y)
    (hy : (Matrix.of fun i j =>
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det ≠ 0) (i j k : Fin n) :
    christoffel g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) k =
      ∑ l, (1 / 2 : ℝ) *
        (fderiv ℝ (fun z => g z (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) y
            (EuclideanSpace.single i 1)
          + fderiv ℝ (fun z => g z (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) y
            (EuclideanSpace.single j 1)
          - fderiv ℝ (fun z => g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y
            (EuclideanSpace.single l 1)) *
        (Matrix.of fun a b =>
          g y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))⁻¹ l k := by
  rw [christoffel, inverse_apply_eq_sum _ hy]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [christoffelLower_apply, fderiv_apply_apply hd, fderiv_apply_apply hd,
    fderiv_apply_apply hd]
  ring

end Coordinates

end LeviCivita

end LeviCivitaProperty

section WarpedMetrics

open scoped Topology

/-- The family `g` of bilinear forms on three-space is the metric `dr² + f(r)² dμ² + h(r)² dλ²`,
where `(r, μ, λ)` are the three coordinates of the point. -/
def IsWarped (f h : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : Prop :=
  ∀ y u v, g y u v = u 0 * v 0 + f (y 0) ^ 2 * (u 1 * v 1) + h (y 0) ^ 2 * (u 2 * v 2)

/-- The metric `dr² + f(r)² dμ² + h(r)² dλ²` exists: it is `Riemannian.warpedMetric f h`. -/
theorem isWarped_warpedMetric (f h : ℝ → ℝ) : IsWarped f h (warpedMetric f h) :=
  warpedMetric_apply f h

/-- The metric `dr² + f(r)² dμ² + h(r)² dλ²` is unique. -/
theorem IsWarped.eq {f h : ℝ → ℝ} {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hg : IsWarped f h g) :
    g = warpedMetric f h := by
  funext y
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [hg, warpedMetric_apply]

namespace Warped

variable {f h : ℝ → ℝ} {y : E3}

/-- The Christoffel symbols of a warped metric, at a point where `f` and `h` are differentiable
and do not vanish. -/
theorem christoffel_eq (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v : E3) :
    christoffel (warpedMetric f h) y u v = warpedChristoffel f h y u v := by
  rw [christoffel, christoffelLower, inverse_warpedMetric_koszul hf hh hf0 hh0]
  norm_num

/-- The Christoffel symbols of the first kind of a warped metric: the number `g(Γ(u, v), w)`. -/
theorem christoffel_lower (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v w : E3) :
    warpedMetric f h y (christoffel (warpedMetric f h) y u v) w =
      f (y 0) * deriv f (y 0) * (u 0 * v 1 * w 1 + u 1 * v 0 * w 1 - u 1 * v 1 * w 0)
        + h (y 0) * deriv h (y 0) * (u 0 * v 2 * w 2 + u 2 * v 0 * w 2 - u 2 * v 2 * w 0) := by
  rw [christoffel_eq hf hh hf0 hh0, warpedMetric_apply, warpedChristoffel]
  simp
  field_simp
  ring

/-- The Christoffel symbols of a warped metric near a point where `f` and `h` are twice
continuously differentiable and do not vanish. -/
theorem eventually_christoffel_eq (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) :
    ∀ᶠ z in 𝓝 y, ∀ v w,
      christoffel (warpedMetric f h) z v w = warpedChristoffel f h z v w :=
  (eventually_differentiableAt_and_ne hf hh hf0 hh0).mono fun _ hz v w =>
    christoffel_eq hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 v w

/-- The curvature tensor of a warped metric: the number `g(R(u, v) w, t)`. -/
theorem curvature_apply (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v w t : E3) :
    warpedMetric f h y (curvature (warpedMetric f h) y u v w) t =
      -(deriv (deriv f) (y 0) * f (y 0) * ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))
        + deriv (deriv h) (y 0) * h (y 0) * ((u 0 * v 2 - u 2 * v 0) * (t 0 * w 2 - t 2 * w 0))
        + deriv f (y 0) * deriv h (y 0) * f (y 0) * h (y 0)
          * ((u 1 * v 2 - u 2 * v 1) * (t 1 * w 2 - t 2 * w 1))) :=
  warpedMetric_curvature_of_eventuallyEq (hf.differentiableAt (by simp))
    (hh.differentiableAt (by simp)) (differentiableAt_deriv_of_contDiffAt hf)
    (differentiableAt_deriv_of_contDiffAt hh) hf0 hh0
    (eventually_christoffel_eq hf hh hf0 hh0) u v w t

/-- The sectional curvatures of a warped metric. -/
theorem sectionalCurvature_eq (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v : E3) :
    sectionalCurvature (warpedMetric f h) y u v =
      -(deriv (deriv f) (y 0) * f (y 0) * (u 0 * v 1 - u 1 * v 0) ^ 2
        + deriv (deriv h) (y 0) * h (y 0) * (u 0 * v 2 - u 2 * v 0) ^ 2
        + deriv f (y 0) * deriv h (y 0) * f (y 0) * h (y 0) * (u 1 * v 2 - u 2 * v 1) ^ 2)
      / (f (y 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 + h (y 0) ^ 2 * (u 0 * v 2 - u 2 * v 0) ^ 2
        + f (y 0) ^ 2 * h (y 0) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2) := by
  rw [sectionalCurvature, curvature_apply hf hh hf0 hh0, warpedMetric_gram]
  ring

/-- The sectional curvature of a warped metric depends only on the plane spanned by the two
vectors. -/
theorem sectionalCurvature_plane (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v : E3) {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    sectionalCurvature (warpedMetric f h) y (a • u + b • v) (c • u + d • v) =
      sectionalCurvature (warpedMetric f h) y u v := by
  have hm : ∀ i j : Fin 3,
      (a • u + b • v) i * (c • u + d • v) j - (a • u + b • v) j * (c • u + d • v) i =
        (a * d - b * c) * (u i * v j - u j * v i) := fun i j => by
    simp
    ring
  have key : ∀ k p q s p' q' s' A B C : ℝ, k ≠ 0 →
      -(p * (k * A) ^ 2 + q * (k * B) ^ 2 + s * (k * C) ^ 2)
          / (p' * (k * A) ^ 2 + q' * (k * B) ^ 2 + s' * (k * C) ^ 2) =
        -(p * A ^ 2 + q * B ^ 2 + s * C ^ 2) / (p' * A ^ 2 + q' * B ^ 2 + s' * C ^ 2) := by
    intro k p q s p' q' s' A B C hk
    rw [show -(p * (k * A) ^ 2 + q * (k * B) ^ 2 + s * (k * C) ^ 2) =
        k ^ 2 * -(p * A ^ 2 + q * B ^ 2 + s * C ^ 2) by ring,
      show p' * (k * A) ^ 2 + q' * (k * B) ^ 2 + s' * (k * C) ^ 2 =
        k ^ 2 * (p' * A ^ 2 + q' * B ^ 2 + s' * C ^ 2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hk)]
  rw [sectionalCurvature_eq hf hh hf0 hh0, sectionalCurvature_eq hf hh hf0 hh0, hm, hm, hm]
  exact key _ _ _ _ _ _ _ _ _ _ hdet

/-- Every sectional curvature of a warped metric is a convex combination of `-f''/f`, `-h''/h`
and `-f'h'/(fh)`. -/
theorem sectionalCurvature_convex (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      sectionalCurvature (warpedMetric f h) y u v =
        α * (-deriv (deriv f) (y 0) / f (y 0)) + β * (-deriv (deriv h) (y 0) / h (y 0))
          + γ * (-(deriv f (y 0) * deriv h (y 0)) / (f (y 0) * h (y 0))) := by
  have hpos := warpedMetric_gram_pos (f := f) (h := h) (y := y) hf0 hh0 huv
  set D := f (y 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 + h (y 0) ^ 2 * (u 0 * v 2 - u 2 * v 0) ^ 2
    + f (y 0) ^ 2 * h (y 0) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2 with hD
  refine ⟨f (y 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 / D,
    h (y 0) ^ 2 * (u 0 * v 2 - u 2 * v 0) ^ 2 / D,
    f (y 0) ^ 2 * h (y 0) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2 / D,
    by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, ← add_div, ← hD, div_self hpos.ne']
  · rw [sectionalCurvature_eq hf hh hf0 hh0, ← hD]
    field_simp
    ring

/-- The constant-curvature case: if `f'' = -k f`, `h'' = -k h` and `f' h' = -k f h` at the point,
then every sectional curvature of the warped metric there equals `k`. -/
theorem sectionalCurvature_eq_of_ode {k : ℝ} (hf : ContDiffAt ℝ 2 f (y 0))
    (hh : ContDiffAt ℝ 2 h (y 0)) (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0)
    (h1 : deriv (deriv f) (y 0) = -k * f (y 0)) (h2 : deriv (deriv h) (y 0) = -k * h (y 0))
    (h3 : deriv f (y 0) * deriv h (y 0) = -k * (f (y 0) * h (y 0)))
    {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric f h) y u v = k := by
  have hpos := warpedMetric_gram_pos (f := f) (h := h) (y := y) hf0 hh0 huv
  rw [sectionalCurvature_eq hf hh hf0 hh0, div_eq_iff hpos.ne']
  linear_combination (-(f (y 0) * (u 0 * v 1 - u 1 * v 0) ^ 2)) * h1
    + (-(h (y 0) * (u 0 * v 2 - u 2 * v 0) ^ 2)) * h2
    + (-(f (y 0) * h (y 0) * (u 1 * v 2 - u 2 * v 1) ^ 2)) * h3

/-- The warped metric with `f = h = exp` has all sectional curvatures equal to `-1`. -/
theorem sectionalCurvature_exp (y : E3) {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric Real.exp Real.exp) y u v = -1 :=
  sectionalCurvature_eq_of_ode Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt
    (Real.exp_ne_zero _) (Real.exp_ne_zero _) (by simp) (by simp) (by simp) huv

/-- The warped metric with `f = a eʳ`, `h = b eʳ` has all sectional curvatures equal to `-1`. -/
theorem sectionalCurvature_const_mul_exp {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (y : E3) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric (fun r => a * Real.exp r) fun r => b * Real.exp r) y u v =
      -1 := by
  have hd : ∀ c : ℝ, deriv (fun r => c * Real.exp r) = fun r => c * Real.exp r := fun c => by
    funext r
    simp
  refine sectionalCurvature_eq_of_ode (contDiffAt_const.mul Real.contDiff_exp.contDiffAt)
    (contDiffAt_const.mul Real.contDiff_exp.contDiffAt) (mul_ne_zero ha (Real.exp_ne_zero _))
    (mul_ne_zero hb (Real.exp_ne_zero _)) ?_ ?_ ?_ huv
  · simp only [hd]
    ring
  · simp only [hd]
    ring
  · simp only [hd]
    ring

/-- The warped metric with `f = a sinh r`, `h = b cosh r`, hyperbolic space in cylindrical
coordinates around a geodesic, has all sectional curvatures equal to `-1` away from the axis. -/
theorem sectionalCurvature_sinh_cosh {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {y : E3}
    (hy : y 0 ≠ 0) {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric (fun r => a * Real.sinh r) fun r => b * Real.cosh r)
      y u v = -1 := by
  have hs : ∀ c : ℝ, deriv (fun r => c * Real.sinh r) = fun r => c * Real.cosh r := fun c => by
    funext r
    simp
  have hc : ∀ c : ℝ, deriv (fun r => c * Real.cosh r) = fun r => c * Real.sinh r := fun c => by
    funext r
    simp
  refine sectionalCurvature_eq_of_ode (contDiffAt_const.mul Real.contDiff_sinh.contDiffAt)
    (contDiffAt_const.mul Real.contDiff_cosh.contDiffAt)
    (mul_ne_zero ha (Real.sinh_ne_zero.mpr hy)) (mul_ne_zero hb (Real.cosh_pos _).ne') ?_ ?_ ?_ huv
  · simp only [hs, hc]
    ring
  · simp only [hs, hc]
    ring
  · simp only [hs, hc]
    ring

/-- The warped metric with `f = sin`, `h = cos`, the round three-sphere in Hopf coordinates, has
all sectional curvatures equal to `1`. -/
theorem sectionalCurvature_sin_cos {y : E3} (hs : Real.sin (y 0) ≠ 0) (hc : Real.cos (y 0) ≠ 0)
    {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric Real.sin Real.cos) y u v = 1 := by
  refine sectionalCurvature_eq_of_ode Real.contDiff_sin.contDiffAt Real.contDiff_cos.contDiffAt
    hs hc ?_ ?_ ?_ huv
  · simp [Real.deriv_cos']
  · simp [Real.deriv_cos']
  · simp [Real.deriv_cos']
    ring

/-- The warped metric with `f = r`, `h = 1`, flat space in cylindrical coordinates, has all
sectional curvatures equal to `0` away from the axis. -/
theorem sectionalCurvature_id_one {y : E3} (hy : y 0 ≠ 0) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (warpedMetric (fun r => r) fun _ => 1) y u v = 0 := by
  refine sectionalCurvature_eq_of_ode contDiffAt_id contDiffAt_const hy one_ne_zero ?_ ?_ ?_ huv
  · simp
  · simp
  · simp

end Warped

end WarpedMetrics

section CompleteMetrics

open scoped Manifold ENNReal Topology ContDiff
open Bundle Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- A metric is complete as soon as its Cauchy sequences converge in the topology of the
manifold. -/
theorem IsComplete.of_tendsto
    (h : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ u : ℕ → M, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ k ≥ N,
        Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < ENNReal.ofReal ε) →
        ∃ x, Tendsto u atTop (𝓝 x)) : IsComplete g := by
  intro u hu
  obtain ⟨x, hx⟩ := h u hu
  exact ⟨x, tendsto_riemannianEDist_of_tendsto g hx⟩

/-- On a regular manifold a metric is complete exactly when its Cauchy sequences converge in the
topology of the manifold. -/
theorem IsComplete.iff_tendsto [RegularSpace M] :
    IsComplete g ↔
      letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ u : ℕ → M, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ k ≥ N,
        Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < ENNReal.ofReal ε) →
        ∃ x, Tendsto u atTop (𝓝 x) := by
  refine ⟨fun h u hu => ?_, IsComplete.of_tendsto g⟩
  obtain ⟨x, hx⟩ := h u hu
  exact ⟨x, tendsto_of_tendsto_riemannianEDist g hx⟩

/-- A smooth Riemannian metric on a compact Hausdorff manifold is complete. -/
theorem IsComplete.of_compactSpace [T2Space M] [CompactSpace M] : IsComplete g :=
  IsComplete.of_tendsto g fun _ hu => exists_tendsto_of_compactSpace g hu

end General

section Link

variable {M : Type*} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- On a Riemannian manifold of Mathlib, whose distance is the Riemannian distance of its metric,
the metric is complete exactly when the space is a complete metric space. -/
theorem IsComplete.iff_completeSpace
    (h : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsRiemannianManifold 𝓘(ℝ, E) M) : IsComplete g ↔ CompleteSpace M := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hd : ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = edist x y :=
    fun x y => (h.out x y).symm
  constructor
  · intro hc
    refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨x, hx⟩ := hc u fun ε hε => by
      obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu _ (ENNReal.ofReal_pos.2 hε)
      exact ⟨N, fun m hm k hk => by rw [hd]; exact hN m hm k hk⟩
    refine ⟨x, EMetric.tendsto_atTop.2 fun r hr => ?_⟩
    obtain ⟨N, hN⟩ := (forall_ofReal_iff (P := fun r => ∃ N, ∀ m ≥ N,
      Manifold.riemannianEDist 𝓘(ℝ, E) (u m) x < r)
      (fun a b hab ⟨N, hN⟩ => ⟨N, fun m hm => (hN m hm).trans_le hab⟩)).1 hx r hr
    exact ⟨N, fun m hm => by rw [← hd]; exact hN m hm⟩
  · intro hc u hu
    have hcs : CauchySeq u := EMetric.cauchySeq_iff.2 fun r hr => by
      obtain ⟨N, hN⟩ := (forall_ofReal_iff (P := fun r => ∃ N, ∀ m ≥ N, ∀ k ≥ N,
        Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < r)
        (fun a b hab ⟨N, hN⟩ => ⟨N, fun m hm k hk => (hN m hm k hk).trans_le hab⟩)).1 hu r hr
      exact ⟨N, fun m hm k hk => by rw [← hd]; exact hN m hm k hk⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨x, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.1 hx _ (ENNReal.ofReal_pos.2 hε)
    exact ⟨N, fun m hm => by rw [hd]; exact hN m hm⟩

end Link

section Examples

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The flat metric of an inner product space is complete exactly when the space is. -/
theorem IsComplete.flatMetric_iff : IsComplete (flatMetric F) ↔ CompleteSpace F :=
  IsComplete.iff_completeSpace (flatMetric F) (inferInstance : IsRiemannianManifold 𝓘(ℝ, F) F)

/-- A metric on an inner product space whose inner products are those of the space is complete
exactly when the space is. -/
theorem IsComplete.inner_iff
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x))
    (hg : ∀ x v w : F, g.inner x v w = inner ℝ v w) : IsComplete g ↔ CompleteSpace F := by
  have : g = flatMetric F := ContMDiffRiemannianMetric.ext_inner hg
  rw [this]
  exact IsComplete.flatMetric_iff F

/-- Hyperbolic three-space, the metric `dr² + e^{2r} (dμ² + dλ²)` on `ℝ³`, is complete. -/
theorem isComplete_hyperbolicMetric : IsComplete hyperbolicMetric := by
  refine IsComplete.of_tendsto _ fun u hu => warpedMetric_exp_complete u fun r hr => ?_
  obtain ⟨N, hN⟩ := (forall_ofReal_iff (P := fun r => ∃ N, ∀ m ≥ N, ∀ k ≥ N,
    (letI : RiemannianBundle (fun x : E3 => TangentSpace 𝓘(ℝ, E3) x) :=
        ⟨hyperbolicMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E3) (u m) (u k)) < r)
    (fun a b hab ⟨N, hN⟩ => ⟨N, fun m hm k hk => (hN m hm k hk).trans_le hab⟩)).1 hu r hr
  exact ⟨N, fun m hm k hk =>
    lt_of_eq_of_lt (riemannianEDist_eq_sqrt hyperbolicMetric (u m) (u k)).symm (hN m hm k hk)⟩

/-- The metric `e^{-2x} dx²` on the line is not complete: the sequence `0, 1, 2, …` is a Cauchy
sequence for it and does not converge. -/
theorem not_isComplete_expMetric : ¬ IsComplete expMetric := by
  intro h
  obtain ⟨x, hx⟩ := (IsComplete.iff_tendsto expMetric).1 h (fun n => (n : ℝ))
    cauchy_natCast_expMetric
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop x hx

end Examples

end CompleteMetrics

section Transport

open scoped Manifold ContDiff Topology
open Bundle
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X]

/-- The atlas of `Y` whose charts are the charts of `X` read through a homeomorphism
`h : X ≃ₜ Y`. -/
@[reducible] def chartedSpace (h : X ≃ₜ Y) : ChartedSpace E Y where
  atlas := (fun e => h.symm.toOpenPartialHomeomorph.trans e) '' atlas E X
  chartAt y := h.symm.toOpenPartialHomeomorph.trans (chartAt E (h.symm y))
  mem_chart_source y := by simp
  chart_mem_atlas y := Set.mem_image_of_mem _ (chart_mem_atlas E _)

omit [NormedSpace ℝ E] [ChartedSpace E X] in
/-- The transition map between two charts read through `h` is the transition map between the
charts. -/
theorem trans_symm_trans (h : X ≃ₜ Y) (e e' : OpenPartialHomeomorph X E) :
    (h.symm.toOpenPartialHomeomorph.trans e).symm.trans
        (h.symm.toOpenPartialHomeomorph.trans e') = e.symm.trans e' := by
  ext y
  · simp
  · simp
  · simp

/-- With the atlas read through `h`, the space `Y` is a smooth manifold when `X` is. -/
theorem isManifold (h : X ≃ₜ Y) [IsManifold 𝓘(ℝ, E) ∞ X] :
    @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ Y _ (chartedSpace h) := by
  let _ := chartedSpace (E := E) h
  refine { compatible := ?_ }
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  rw [trans_symm_trans]
  exact HasGroupoid.compatible he he'

section Maps

variable [ChartedSpace E Y] (h : X ≃ₜ Y)
  (hc : ∀ y : Y, chartAt E y = h.symm.toOpenPartialHomeomorph.trans (chartAt E (h.symm y)))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

include hc

omit [NormedSpace ℝ E] in
/-- A point lies in the domain of a chart of `Y` exactly when its image by `h.symm` lies in the
domain of the chart of `X`. -/
theorem mem_chart_source_iff (y₀ y : Y) :
    y ∈ (chartAt E y₀).source ↔ h.symm y ∈ (chartAt E (h.symm y₀)).source := by
  rw [hc]
  simp

/-- The chart of `Y` at `y` is the chart of `X` at `h.symm y` after `h.symm`. -/
theorem coe_extChartAt (y : Y) :
    ⇑(extChartAt 𝓘(ℝ, E) y) = ⇑(extChartAt 𝓘(ℝ, E) (h.symm y)) ∘ h.symm := by
  rw [extChartAt, hc]
  rfl

/-- The inverse of the chart of `Y` at `y` is `h` after the inverse of the chart of `X` at
`h.symm y`. -/
theorem coe_extChartAt_symm (y : Y) :
    ⇑(extChartAt 𝓘(ℝ, E) y).symm = h ∘ (extChartAt 𝓘(ℝ, E) (h.symm y)).symm := by
  rw [extChartAt, hc]
  rfl

/-- A map into `Y` and its composition with `h.symm` have the same expression in charts. -/
theorem writtenInExtChartAt_symm_comp (f : N → Y) (a : N) :
    writtenInExtChartAt J 𝓘(ℝ, E) a (h.symm ∘ f) = writtenInExtChartAt J 𝓘(ℝ, E) a f := by
  simp only [writtenInExtChartAt, coe_extChartAt h hc]
  rfl

/-- A map into `Y` is differentiable exactly when its composition with `h.symm` is. -/
theorem mdifferentiableWithinAt_symm_comp_iff (f : N → Y) (s : Set N) (a : N) :
    MDifferentiableWithinAt J 𝓘(ℝ, E) (h.symm ∘ f) s a ↔
      MDifferentiableWithinAt J 𝓘(ℝ, E) f s a := by
  rw [mdifferentiableWithinAt_iff', mdifferentiableWithinAt_iff',
    writtenInExtChartAt_symm_comp h hc, ← h.symm.comp_continuousWithinAt_iff]

/-- A map into `Y` and its composition with `h.symm` have the same derivative. -/
theorem mfderivWithin_symm_comp (f : N → Y) (s : Set N) (a : N) :
    mfderivWithin J 𝓘(ℝ, E) (h.symm ∘ f) s a = mfderivWithin J 𝓘(ℝ, E) f s a := by
  simp only [mfderivWithin, writtenInExtChartAt_symm_comp h hc]
  classical
  exact if_congr (mdifferentiableWithinAt_symm_comp_iff h hc f s a) rfl rfl

/-- A map into `Y` is `Cᵏ` exactly when its composition with `h.symm` is. -/
theorem contMDiffWithinAt_symm_comp_iff (f : N → Y) (s : Set N) (a : N) (k : WithTop ℕ∞) :
    ContMDiffWithinAt J 𝓘(ℝ, E) k (h.symm ∘ f) s a ↔ ContMDiffWithinAt J 𝓘(ℝ, E) k f s a := by
  rw [contMDiffWithinAt_iff, contMDiffWithinAt_iff, ← h.symm.comp_continuousWithinAt_iff,
    coe_extChartAt h hc]
  rfl

/-- A map from `X`, composed with `h.symm`, has at `y` the expression in charts of the map at
`h.symm y`. -/
theorem writtenInExtChartAt_comp_symm (f : X → N) (y : Y) :
    writtenInExtChartAt 𝓘(ℝ, E) J y (f ∘ h.symm) =
      writtenInExtChartAt 𝓘(ℝ, E) J (h.symm y) f := by
  simp only [writtenInExtChartAt, coe_extChartAt_symm h hc]
  funext z
  simp

/-- The chart of `Y` at `y` and the chart of `X` at `h.symm y` take the same value at these
points. -/
theorem extChartAt_apply_self (y : Y) :
    extChartAt 𝓘(ℝ, E) y y = extChartAt 𝓘(ℝ, E) (h.symm y) (h.symm y) := by
  rw [coe_extChartAt h hc]
  rfl

/-- A map from `X` is `Cᵏ` at `h.symm y` exactly when its composition with `h.symm` is `Cᵏ` at
`y`. -/
theorem contMDiffAt_comp_symm_iff (f : X → N) (y : Y) (k : WithTop ℕ∞) :
    ContMDiffAt 𝓘(ℝ, E) J k (f ∘ h.symm) y ↔ ContMDiffAt 𝓘(ℝ, E) J k f (h.symm y) := by
  rw [contMDiffAt_iff, contMDiffAt_iff, h.symm.comp_continuousAt_iff',
    extChartAt_apply_self h hc]
  have := writtenInExtChartAt_comp_symm h hc (J := J) f y
  simp only [writtenInExtChartAt] at this
  rw [this]

end Maps

/-- In the trivialization at `x₀` of the bundle of bilinear forms on the tangent spaces, a form
`B` at a point `x` of the chart at `x₀` reads `(u, v) ↦ B (A u, A v)`, with `A` the inverse of the
trivialization of the tangent bundle. -/
theorem trivializationAt_form_apply {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {x₀ x : M} (hx : x ∈ (chartAt E x₀).source)
    (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (u v : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        ⟨x, B⟩).2 u v =
      B ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x u)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x v) := by
  have hb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    simpa using hx
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have hb' : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hb, Set.mem_univ _⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb']
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L _)
    (Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℝ x)

section Metric

variable [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ Y] (h : X ≃ₜ Y)
  (hc : ∀ y : Y, chartAt E y = h.symm.toOpenPartialHomeomorph.trans (chartAt E (h.symm y)))

include hc

/-- The trivializations of the tangent bundles of `Y` and of `X` correspond. -/
theorem symmL_trivializationAt {y₀ y : Y} (hy : y ∈ (chartAt E y₀).source) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀).symmL ℝ y =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (h.symm y₀)).symmL ℝ (h.symm y) := by
  have hy' : h.symm y ∈ (chartAt E (h.symm y₀)).source := (mem_chart_source_iff h hc y₀ y).1 hy
  rw [TangentBundle.symmL_trivializationAt hy, TangentBundle.symmL_trivializationAt hy',
    ← mfderivWithin_symm_comp h hc, coe_extChartAt_symm h hc, coe_extChartAt h hc]
  have : ⇑h.symm ∘ ⇑h ∘ ↑(extChartAt 𝓘(ℝ, E) (h.symm y₀)).symm =
      ↑(extChartAt 𝓘(ℝ, E) (h.symm y₀)).symm := by
    funext z
    simp
  rw [this]
  rfl

/-- The metric of `Y` whose inner product at `y` is that of a metric of `X` at `h.symm y`. -/
noncomputable def metric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ, E) y) where
  inner y := g.inner (h.symm y)
  symm y := g.symm (h.symm y)
  pos y := g.pos (h.symm y)
  isVonNBounded y := g.isVonNBounded (h.symm y)
  contMDiff := by
    intro y₀
    refine (Bundle.contMDiffAt_section y₀).2 ?_
    have h1 := (Bundle.contMDiffAt_section (h.symm y₀)).1 (g.contMDiff (h.symm y₀))
    have h2 := (contMDiffAt_comp_symm_iff h hc _ y₀ ∞).2 h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E y₀).open_source.mem_nhds (mem_chart_source E y₀)] with y hy
    have hy' := (mem_chart_source_iff h hc y₀ y).1 hy
    ext u v
    refine (trivializationAt_form_apply hy _ u v).trans ?_
    rw [symmL_trivializationAt h hc hy]
    exact (trivializationAt_form_apply hy' _ u v).symm

/-- A path of `Y` and the path of `X` it gives by `h.symm` have the same length: the Riemannian
distance of `X` is at most that of `Y`. -/
theorem riemannianEDist_symm_le
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x))
    (a b : Y) :
    (letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (h.symm a) (h.symm b)) ≤
    (letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E) y) :=
        ⟨(metric h hc g).toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) a b) := by
  let _ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E) y) :=
    ⟨(metric h hc g).toRiemannianMetric⟩
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  have hγ' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (h.symm ∘ γ) (Set.Icc 0 1) :=
    fun t ht => (contMDiffWithinAt_symm_comp_iff h hc γ _ t 1).2 (hγ t ht)
  refine (Manifold.riemannianEDist_le_pathELength hγ' (by simp [h0]) (by simp [h1])
    zero_le_one).trans_lt ?_
  have : Manifold.pathELength 𝓘(ℝ, E) (h.symm ∘ γ) 0 1 = Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
      Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    refine MeasureTheory.lintegral_congr fun t => ?_
    rw [mfderivWithin_symm_comp h hc]
    rfl
  rwa [this]

/-- The metric read through `h` is complete when the metric of `X` is. -/
theorem isComplete_metric [RegularSpace X]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x))
    (hg : IsComplete g) : IsComplete (metric h hc g) := by
  refine IsComplete.of_tendsto _ fun u hu => ?_
  obtain ⟨x, hx⟩ := hg (fun n => h.symm (u n)) fun ε hε => by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm k hk =>
      (riemannianEDist_symm_le h hc g (u m) (u k)).trans_lt (hN m hm k hk)⟩
  have h1 := tendsto_of_tendsto_riemannianEDist g hx
  refine ⟨h x, ?_⟩
  have h2 := (h.continuous.tendsto x).comp h1
  simpa [Function.comp_def] using h2

/-- The coordinate expression of the metric read through `h`, in a chart read through `h`, is
the coordinate expression of the metric of `X` in the chart. -/
theorem chartMetric_metric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x))
    (e : OpenPartialHomeomorph X E) (y : E) :
    chartMetric (metric h hc g).inner (h.symm.toOpenPartialHomeomorph.trans e) y =
      chartMetric g.inner e y := by
  have hA : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.symm.toOpenPartialHomeomorph.trans e).symm y =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y := by
    rw [← mfderivWithin_univ, ← mfderivWithin_univ, ← mfderivWithin_symm_comp h hc]
    congr 1
    funext z
    simp
  have key : ∀ z z' : X, z = z' → (g.inner z : E →L[ℝ] E →L[ℝ] ℝ) = g.inner z' := by
    rintro z _ rfl
    rfl
  unfold chartMetric
  simp only [hA]
  exact congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B.bilinearComp _ _) (key _ _ (by simp))

end Metric

end Transport

end Transport

section PinchedMetrics

open scoped Manifold ContDiff Topology
open Bundle
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Pinched

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the identity chart of a normed space the coordinate expression of a metric is the metric
itself. -/
theorem chartMetric_refl (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    chartMetric (M := E) g (OpenPartialHomeomorph.refl E) y = g y := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E).symm y =
      ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_id
  unfold chartMetric
  simp only [h]
  rfl

section Flat

/-- Euclidean space with its flat metric: complete, with all sectional curvatures `0`. -/
theorem admits_flat (n : ℕ) :
    AdmitsCompleteMetricWithCurvatureIn n (EuclideanSpace ℝ (Fin n)) {0} := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    flatMetric (EuclideanSpace ℝ (Fin n)),
    (IsComplete.flatMetric_iff (EuclideanSpace ℝ (Fin n))).2 inferInstance, ?_⟩
  intro e he y _ u v _
  rw [chartedSpaceSelf_atlas] at he
  subst he
  have : chartMetric (M := EuclideanSpace ℝ (Fin n)) (flatMetric (EuclideanSpace ℝ (Fin n))).inner
      (OpenPartialHomeomorph.refl _) = fun _ => innerSL ℝ := by
    funext z
    exact chartMetric_refl (fun _ => innerSL ℝ) z
  rw [this, Constant.sectionalCurvature_eq_zero]
  rfl

/-- In dimension at most one there are no planes: the real line admits a complete metric with
curvatures in the empty set. -/
theorem admits_line_empty :
    AdmitsCompleteMetricWithCurvatureIn 1 (EuclideanSpace ℝ (Fin 1)) ∅ := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    flatMetric (EuclideanSpace ℝ (Fin 1)),
    (IsComplete.flatMetric_iff (EuclideanSpace ℝ (Fin 1))).2 inferInstance, ?_⟩
  intro e _ y _ u v huv
  have h := huv.fintype_card_le_finrank
  simp at h

end Flat

section NonExamples

/-- With at least two dimensions there are planes at every point: no nonempty space admits a
metric with curvatures in the empty set. -/
theorem not_admits_empty {n : ℕ} (hn : 2 ≤ n) (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ AdmitsCompleteMetricWithCurvatureIn n X ∅ := by
  rintro ⟨_, _, c, _, g, _, hK⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    simp [i, j, Fin.ext_iff]
  have hli : LinearIndependent ℝ ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) hst
    have hj := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w j) hst
    simp [hij, hij.symm] at hi hj
    exact ⟨hi, hj⟩
  exact hK (chartAt _ x) (chart_mem_atlas _ x) (chartAt _ x x)
    ((chartAt _ x).map_source (mem_chart_source _ x)) _ _ hli

/-- A finite nonempty space is not a manifold of positive dimension. -/
theorem not_admits_of_finite {n : ℕ} (hn : 0 < n) (X : Type*) [TopologicalSpace X] [Finite X]
    [Nonempty X] (K : Set ℝ) : ¬ AdmitsCompleteMetricWithCurvatureIn n X K := by
  rintro ⟨_, _, c, _, _, _, _⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have hfin : (chartAt (EuclideanSpace ℝ (Fin n)) x).target.Finite := by
    rw [← (chartAt (EuclideanSpace ℝ (Fin n)) x).image_source_eq_target]
    exact Set.toFinite _
  have hopen := (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target
  have hne : (chartAt (EuclideanSpace ℝ (Fin n)) x).target.Nonempty :=
    ⟨_, (chartAt _ x).map_source (mem_chart_source _ x)⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have huniv := (IsClopen.eq_univ ⟨hfin.isClosed, hopen⟩ hne)
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end NonExamples

section Charts

/-- In the chart `x ↦ 2 x` of the line the metric `dx²` reads `(1 / 4) dy²`: the coordinate
expression of a metric takes the derivative of the chart into account. -/
theorem chartMetric_two_smul (y : ℝ) :
    chartMetric (M := ℝ) (fun _ => ContinuousLinearMap.mul ℝ ℝ)
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph y 1 1 = 1 / 4 := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph.symm y =
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    have : ((Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph.symm : ℝ → ℝ) =
        fun z => (2 : ℝ)⁻¹ • z := by
      funext z
      rfl
    rw [this]
    exact ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_smul (2 : ℝ)⁻¹).fderiv
  unfold chartMetric
  simp only [h]
  change ((2 : ℝ)⁻¹ * 1) * ((2 : ℝ)⁻¹ * 1) = 1 / 4
  norm_num

end Charts

section Hyperbolic

/-- On `ℝⁿ` with its standard smooth structure a complete metric whose sectional curvatures,
computed from its expression in the coordinates of `ℝⁿ`, lie in `K` is a witness of
`AdmitsCompleteMetricWithCurvatureIn`. -/
theorem admits_of_coordinates {n : ℕ}
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)) {K : Set ℝ}
    (hc : IsComplete g)
    (hK : ∀ y u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] →
      sectionalCurvature (E := EuclideanSpace ℝ (Fin n)) g.inner y u v ∈ K) :
    AdmitsCompleteMetricWithCurvatureIn n (EuclideanSpace ℝ (Fin n)) K := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, g, hc, ?_⟩
  intro e he y _ u v huv
  rw [chartedSpaceSelf_atlas] at he
  subst he
  have h : chartMetric (M := EuclideanSpace ℝ (Fin n)) g.inner
      (OpenPartialHomeomorph.refl _) = g.inner := by
    funext z
    exact chartMetric_refl (E := EuclideanSpace ℝ (Fin n)) g.inner z
  rw [h]
  exact hK y u v huv

/-- Hyperbolic three-space: `ℝ³` admits a complete metric with all sectional curvatures `-1`. -/
theorem admits_hyperbolic :
    AdmitsCompleteMetricWithCurvatureIn 3 (EuclideanSpace ℝ (Fin 3)) {-1} :=
  admits_of_coordinates hyperbolicMetric isComplete_hyperbolicMetric
    fun y _ _ huv => Warped.sectionalCurvature_exp y huv

/-- A complete metric `dr² + f(r)² dμ² + h(r)² dλ²` on `ℝ³`, with `f` and `h` twice continuously
differentiable without zeros, for which `-f''/f`, `-h''/h` and `-f'h'/(fh)` take their values in
a convex set `K`, is a witness for `K`. -/
theorem admits_of_warped {f h : ℝ → ℝ}
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x))
    (hg : IsWarped f h g.inner) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hf0 : ∀ r, f r ≠ 0) (hh0 : ∀ r, h r ≠ 0) (hc : IsComplete g) {K : Set ℝ}
    (hK : Convex ℝ K) (h1 : ∀ r, -deriv (deriv f) r / f r ∈ K)
    (h2 : ∀ r, -deriv (deriv h) r / h r ∈ K)
    (h3 : ∀ r, -(deriv f r * deriv h r) / (f r * h r) ∈ K) :
    AdmitsCompleteMetricWithCurvatureIn 3 (EuclideanSpace ℝ (Fin 3)) K := by
  refine admits_of_coordinates g hc fun y u v huv => ?_
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩ :=
    Warped.sectionalCurvature_convex (y := y) hf.contDiffAt hh.contDiffAt (hf0 _) (hh0 _) huv
  rw [hg.eq, heq]
  have hβγ : 0 ≤ β + γ := add_nonneg hβ hγ
  rcases eq_or_lt_of_le hβγ with h0 | hpos
  · have hβ0 : β = 0 := by linarith
    have hγ0 : γ = 0 := by linarith
    have hα1 : α = 1 := by linarith
    rw [hβ0, hγ0, hα1]
    simpa using h1 (y 0)
  · have hin : β / (β + γ) * (-deriv (deriv h) (y 0) / h (y 0))
        + γ / (β + γ) * (-(deriv f (y 0) * deriv h (y 0)) / (f (y 0) * h (y 0))) ∈ K :=
      hK (h2 (y 0)) (h3 (y 0)) (div_nonneg hβ hβγ) (div_nonneg hγ hβγ) (by
        field_simp)
    have := hK (h1 (y 0)) hin hα hβγ (by linarith)
    convert this using 1
    simp only [smul_eq_mul]
    field_simp
    ring

end Hyperbolic

section Homeomorph

/-- Admitting a complete metric with curvatures in `K` is a property of the topological space:
it passes to every homeomorphic space, with the atlas and the metric read through the
homeomorphism. -/
theorem admits_of_homeomorph {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set ℝ} (hX : AdmitsCompleteMetricWithCurvatureIn n X K) (h : X ≃ₜ Y) :
    AdmitsCompleteMetricWithCurvatureIn n Y K := by
  obtain ⟨t2, sc, cs, mf, g, hg, hK⟩ := hX
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) X
  have : RegularSpace X := inferInstance
  let cY : ChartedSpace (EuclideanSpace ℝ (Fin n)) Y := Transport.chartedSpace h
  have mY : IsManifold (𝓡 n) ∞ Y := Transport.isManifold h
  refine ⟨h.t2Space, h.symm.secondCountableTopology, cY, mY,
    Transport.metric h (fun _ => rfl) g, Transport.isComplete_metric h _ g hg, ?_⟩
  rintro _ ⟨e, he, rfl⟩ y hy u v huv
  have hy' : y ∈ e.target := by simpa using hy
  have hfun : chartMetric (Transport.metric h (fun _ => rfl) g).inner
      (h.symm.toOpenPartialHomeomorph.trans e) = chartMetric g.inner e :=
    funext fun z => Transport.chartMetric_metric h _ g e z
  rw [hfun]
  exact hK e he y hy' u v huv

end Homeomorph

section DimensionZero

/-- A manifold of dimension zero is discrete. -/
theorem discreteTopology_of_chartedSpace_zero (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] : DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have h : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source _ x, fun y hy => ?_⟩
    exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
      (Subsingleton.elim _ _)
  rw [← h]
  exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source

/-- A discrete second countable space is countable. -/
theorem countable_of_discrete_of_secondCountable (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [SecondCountableTopology X] : Countable X := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have : s = Set.univ := by
    rw [← hd.closure_eq, (isClosed_discrete s).closure_eq]
  rw [← Set.countable_univ_iff, ← this]
  exact hs

/-- The tangent vectors of a manifold of dimension zero vanish. -/
theorem tangent_eq_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] {x : X} (v : TangentSpace (𝓡 0) x) : v = 0 :=
  Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- The zero form on the tangent spaces of a discrete space, a manifold of dimension zero with
one chart for each point: it is a smooth Riemannian metric. -/
noncomputable def zeroMetric (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    haveI : IsManifold (𝓡 0) ∞ X := IsManifold.of_discreteTopology _
    ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : X => TangentSpace (𝓡 0) x) :=
  haveI : IsManifold (𝓡 0) ∞ X := IsManifold.of_discreteTopology _
  { inner := fun _ => 0
    symm := fun _ _ _ => rfl
    pos := fun _ v hv => absurd (tangent_eq_zero v) hv
    isVonNBounded := fun x =>
      haveI : Subsingleton (TangentSpace (𝓡 0) x) :=
        ⟨fun a b => (tangent_eq_zero a).trans (tangent_eq_zero b).symm⟩
      Bornology.IsVonNBounded.of_subsingleton
    contMDiff := contMDiff_of_discreteTopology }

/-- In a discrete manifold two points at finite Riemannian distance are equal: a path joining
them is constant. -/
theorem eq_of_riemannianEDist_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [DiscreteTopology M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] {x y : M}
    (h : Manifold.riemannianEDist 𝓘(ℝ, E) x y < ⊤) : x = y := by
  obtain ⟨γ, h0, h1, hγ, -⟩ := Manifold.exists_lt_of_riemannianEDist_lt h
  have hc : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have := hc.subsingleton (Set.mem_image_of_mem γ (Set.left_mem_Icc.2 zero_le_one))
    (Set.mem_image_of_mem γ (Set.right_mem_Icc.2 zero_le_one))
  rw [← h0, ← h1]
  exact this

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- In dimension zero the spaces that admit a complete metric, with curvatures in any set, are
the countable discrete spaces. -/
theorem admits_zero_iff (X : Type*) [TopologicalSpace X] (K : Set ℝ) :
    AdmitsCompleteMetricWithCurvatureIn 0 X K ↔ DiscreteTopology X ∧ Countable X := by
  constructor
  · rintro ⟨-, h2, hc, -, -⟩
    have hd := discreteTopology_of_chartedSpace_zero X
    exact ⟨hd, countable_of_discrete_of_secondCountable X⟩
  · rintro ⟨hd, hc⟩
    have hm : IsManifold (𝓡 0) ∞ X := IsManifold.of_discreteTopology _
    refine ⟨inferInstance, inferInstance, inferInstance, hm, zeroMetric X, ?_, ?_⟩
    · intro u hu
      obtain ⟨N, hN⟩ := hu 1 one_pos
      refine ⟨u N, fun ε hε => ⟨N, fun m hm => ?_⟩⟩
      let _ : RiemannianBundle (fun x : X => TangentSpace (𝓡 0) x) :=
        ⟨(zeroMetric X).toRiemannianMetric⟩
      have : u m = u N :=
        eq_of_riemannianEDist_lt_top ((hN m hm N le_rfl).trans ENNReal.ofReal_lt_top)
      rw [this, Manifold.riemannianEDist_self]
      exact ENNReal.ofReal_pos.2 hε
    · intro e _ y _ u v huv
      exact absurd (Subsingleton.elim u 0) (huv.ne_zero 0)

end DimensionZero

end Pinched

end PinchedMetrics

end Riemannian
