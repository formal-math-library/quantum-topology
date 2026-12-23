import Canon.Lemmas.Tangle.Higher.GaussExamples
import Canon.Lemmas.Tangle.Higher.VerticalFibre
import Canon.Published2.NormalGaussMap
import Canon.Published2.StructuredTangle.NormalStructure
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for the normal Gauss map

The normal plane of a regular level set of a function on a Euclidean space is spanned by the
gradient; at a point of the unit sphere it is the line through the point. The normal plane of a
linear subspace is its orthogonal complement. For a smooth family of manifolds embedded in a
Euclidean space the normal Gauss maps of the members together are continuous, and their planes are
the orthogonal complements of those of the tangent Gauss map.

The framings of the library are the homotopies that start at the normal Gauss map.
-/

namespace Published2.NormalGaussMap.Sanity

open HigherBord HigherTangle InnerProductSpace

open scoped ContDiff Gradient Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ : StableFraming I X W V} {c : ℕ} {M₀ : Set X}

/-- The plane at a point is the Gauss plane of the library. -/
theorem toSubmodule_gaussMap (h : ∀ x ∈ M₀, ∃ F : E → Fin c → ℝ, IsLocalEquationAt I M₀ x F)
    (x : M₀) : (gaussMap τ h x).toSubmodule = τ.gaussPlane M₀ x :=
  Submodule.range_starProjection _

/-- A point of the Grassmannian is determined by its plane. -/
theorem eq_of_toSubmodule_eq {P Q : RealGrassmannian c V} (h : P.toSubmodule = Q.toSubmodule) :
    P = Q :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 Q.2.1).mpr h)

/-- A framing of a submanifold is a homotopy that starts at the normal Gauss map. -/
theorem framing_zero {P₀ : Submodule ℝ V} (F : Framing τ c M₀ P₀) (x : M₀) :
    F.toFun x 0 = gaussMap τ F.isSubmanifold x :=
  eq_of_toSubmodule_eq ((F.map_zero x).trans (toSubmodule_gaussMap _ x).symm)

/-- A structure on the normal bundle lies over the normal Gauss map. -/
theorem lift_gaussMap {P : Type*} [TopologicalSpace P] {θ : C(P, RealGrassmannian c V)}
    (S : StructuredTangle.NormalStructure τ θ M₀) (x : M₀) :
    θ (S.lift x) = gaussMap τ S.isSubmanifold x :=
  eq_of_toSubmodule_eq ((S.lift_gauss x).trans (toSubmodule_gaussMap _ x).symm)

end General

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A regular level set of a smooth function is a submanifold of codimension one. -/
theorem isLocalEquation_level {f : V → ℝ} (hf : ContDiff ℝ ∞ f) {x : V} (hx : ∇ f x ≠ 0) :
    IsLocalEquation (f ⁻¹' {f x}) x fun y (_ : Fin 1) => f y - f x := by
  refine ⟨contDiff_pi.2 fun _ => hf.sub contDiff_const, fun w => ?_, Set.univ, isOpen_univ, trivial,
    ?_⟩
  · have hd : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
    refine ⟨(w 0 / ‖∇ f x‖ ^ 2) • ∇ f x, ?_⟩
    ext i
    obtain rfl := Subsingleton.elim i 0
    rw [fderiv_pi fun _ => hd.sub_const _]
    simp only [ContinuousLinearMap.coe_pi', fderiv_sub_const, map_smul, Pi.smul_apply]
    rw [← inner_gradient_left, real_inner_self_eq_norm_sq, smul_eq_mul, div_mul_cancel₀]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  · ext y
    simp [funext_iff, sub_eq_zero]

/-- The normal line of a regular level set is spanned by the gradient. -/
theorem gaussMap_level {f : V → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} {M₀ : Set V}
    (hM : M₀ = f ⁻¹' {a}) (h : ∀ x ∈ M₀, ∃ F : V → Fin 1 → ℝ, IsLocalEquationAt 𝓘(ℝ, V) M₀ x F)
    (x : M₀) (hx : ∇ f (x : V) ≠ 0) :
    (gaussMap (StableFraming.self V) h x).toSubmodule = ℝ ∙ ∇ f (x : V) := by
  subst hM
  obtain ⟨x, rfl⟩ := x
  have hd : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have ht : tangentSpace (f ⁻¹' {f x}) x = (ℝ ∙ ∇ f x)ᗮ := by
    rw [tangentSpace_eq_ker (isLocalEquation_level hf hx) rfl]
    ext v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_gradient_left, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, fderiv_pi fun _ => hd.sub_const _, funext_iff]
    simp [fderiv_sub_const]
  rw [toSubmodule_gaussMap, StableFraming.gaussPlane_self, ht, Submodule.orthogonal_orthogonal]

/-- The normal line of the unit sphere at a point is the line through the point. -/
theorem gaussMap_sphere : ∃ h : ∀ x ∈ Metric.sphere (0 : V) 1, ∃ F : V → Fin 1 → ℝ,
    IsLocalEquationAt 𝓘(ℝ, V) (Metric.sphere (0 : V) 1) x F, ∀ x : Metric.sphere (0 : V) 1,
      (gaussMap (StableFraming.self V) h x).toSubmodule = ℝ ∙ (x : V) := by
  have hg (x : V) : ∇ (fun y : V => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, inner_smul_left]
    simp
  have hM : Metric.sphere (0 : V) 1 = (fun y : V => ‖y‖ ^ 2) ⁻¹' {1} := by
    ext y
    simp [pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero]
  have h₀ (x : Metric.sphere (0 : V) 1) : ∇ (fun y : V => ‖y‖ ^ 2) (x : V) ≠ 0 := by
    rw [hg]
    exact smul_ne_zero two_ne_zero (ne_zero_of_mem_unit_sphere x)
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · have hx' : ‖x‖ ^ 2 = 1 := hM.subset hx
    have hl := isLocalEquation_level (contDiff_norm_sq ℝ) (h₀ ⟨x, hx⟩)
    rw [hx', ← hM] at hl
    exact ⟨_, isLocalEquationAt_self_iff.2 hl⟩
  · rw [gaussMap_level (contDiff_norm_sq ℝ) hM _ _ (h₀ x), hg]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 two_ne_zero) _

/-- The normal plane of a linear subspace is its orthogonal complement. -/
theorem gaussMap_submodule (K : Submodule ℝ V) {c : ℕ}
    (h : ∀ x ∈ (K : Set V), ∃ F : V → Fin c → ℝ, IsLocalEquationAt 𝓘(ℝ, V) K x F) (x : K) :
    (gaussMap (StableFraming.self V) h x).toSubmodule = Kᗮ := by
  rw [toSubmodule_gaussMap, StableFraming.gaussPlane_self, tangentSpace_submodule K x.2]

end Euclidean

section Family

variable {r n d c l : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l) (hc : c + n = r + d)
  (h : ∀ s, ∀ x ∈ fibre σ.M s, ∃ F : EuclideanSpace ℝ (Fin r ⊕ Fin d) → Fin c → ℝ,
    IsLocalEquationAt 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d)) (fibre σ.M s) x F)
include hc

/-- For a smooth family of manifolds embedded in a Euclidean space, the normal planes of the members
are the orthogonal complements of the planes of the tangent Gauss map. -/
theorem gaussMap_fibre (x : σ.M) :
    (gaussMap (StableFraming.self _) (h x.1.2.2) ⟨euclid r d (x.1.1, x.1.2.1), x.2⟩).toSubmodule =
      (σ.gauss x).toSubmoduleᗮ := by
  obtain ⟨x, hx⟩ := x
  have hv : euclid r d (x.1, x.2.1) ∈ fibre σ.M x.2.2 := hx
  have hsub : IsSubmanifold n (fibre σ.M x.2.2) := fun v hv => by
    obtain ⟨F, hF⟩ := h x.2.2 v hv
    exact ⟨c, F, by simp [hc], isLocalEquationAt_self_iff.1 hF⟩
  rw [toSubmodule_gaussMap, StableFraming.gaussPlane_self, σ.toSubmodule_gauss]
  congr 1
  refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) ?_
  · obtain ⟨c', F, -, hF⟩ := hsub _ hv
    rw [tangentSpace_eq_ker hF hv] at hw
    obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hv (by simpa using hw)
    rw [mem_verticalPlane_iff]
    have hd := (euclid r d).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγ
    refine mem_tangentSpace_of_hasDerivAt (hd.fst.prodMk (hd.snd.prodMk
      (hasDerivAt_const (0 : ℝ) x.2.2.1))) ?_ ?_
    · change (((euclid r d).symm (γ 0)).1, ((euclid r d).symm (γ 0)).2, _) = _
      rw [h0, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    · filter_upwards [hM] with t ht
      exact ⟨(((euclid r d).symm (γ t)).1, ((euclid r d).symm (γ t)).2, x.2.2), ht, rfl⟩
  · rw [finrank_tangentSpace hsub hv, σ.finrank_verticalPlane hx]

/-- The normal planes of the members of a smooth family depend continuously on the point and on the
member. -/
theorem continuous_gaussMap_fibre : Continuous fun x : σ.M =>
    gaussMap (StableFraming.self _) (h x.1.2.2) ⟨euclid r d (x.1.1, x.1.2.1), x.2⟩ := by
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
  refine ((continuous_const (y := ContinuousLinearMap.id ℝ _)).sub
    (continuous_subtype_val.comp σ.continuous_gauss)).congr fun x => ?_
  change _ - (σ.gauss x).1 = Subtype.val _
  rw [RealGrassmannian.val_eq_starProjection (σ.gauss x), RealGrassmannian.val_eq_starProjection,
    gaussMap_fibre σ hc h x, Submodule.starProjection_orthogonal]

end Family

end Published2.NormalGaussMap.Sanity
