/-
Tests for two-sided smooth surfaces in 3-manifolds with boundary.
-/
import Canon.Lemmas.Manifold.BoundaryLine
import Canon.Lemmas.Manifold.PointsInto
import Canon.Published2.TwoSidedSurface

/-!
# Tests for two-sided smooth surfaces

In the half-space `x₀ ≥ 0` the unit half-sphere, a disc with its boundary on the boundary plane, and
the planes parallel to the boundary plane are properly embedded two-sided surfaces.  The boundary
plane itself is not, nor is a half-plane that is not closed, nor a single point.
-/

namespace Published2.TwoSidedSurface.Sanity

open Metric Set Filter Topology
open scoped Manifold ContDiff

/-- In the half-space the zero set of a smooth function `F` of three variables is a properly embedded
two-sided surface if `F` and its restriction to the boundary plane are regular at its points. -/
theorem isTwoSidedSurface_setOf {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ x, 0 ≤ x 0 → F x = 0 → ∃ v, (x 0 = 0 → v 0 = 0) ∧ fderiv ℝ F x v ≠ 0) :
    IsTwoSidedSurface {x : EuclideanHalfSpace 3 | F x.1 = 0} := by
  have hd : ∀ x, DifferentiableAt ℝ F x := hF.differentiable (by simp)
  refine ⟨isClosed_singleton.preimage (hF.continuous.comp continuous_subtype_val),
    univ, fun x => F x.1, isOpen_univ, by simp,
    (hF.contMDiff.comp (𝓡∂ 3).contMDiff).contMDiffOn, fun x hx h0 => ?_, fun x hx hb => ?_⟩
  · obtain ⟨v, -, hv⟩ := h x.1 x.2 hx
    rw [Manifold.mfderiv_comp_val_halfSpace (hd _)] at h0
    exact hv (by rw [h0]; rfl)
  · obtain ⟨v, hv, hv'⟩ := h x.1 x.2 hx
    refine ⟨v, (Manifold.mem_boundaryTangentSpace_iff hb v).2
      (hv (Manifold.isBoundaryPoint_halfSpace_self_iff.1 hb)), ?_⟩
    rwa [Manifold.mfderiv_comp_val_halfSpace (hd _)]

/-- The unit half-sphere, a disc that meets the boundary plane in its boundary circle, is a properly
embedded two-sided surface in the half-space. -/
theorem isTwoSidedSurface_halfSphere :
    IsTwoSidedSurface {x : EuclideanHalfSpace 3 | ‖x.1‖ = 1} := by
  have h := isTwoSidedSurface_setOf (F := fun x => ‖x‖ ^ 2 - 1)
    ((contDiff_norm_sq ℝ).sub contDiff_const) fun x _ hx => ⟨x, id, ?_⟩
  · convert h using 3 with x
    rw [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  · rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).fderiv]
    simp [sub_eq_zero.1 hx]

/-- A plane parallel to the boundary plane is a properly embedded two-sided surface. -/
theorem isTwoSidedSurface_plane {c : ℝ} (hc : 0 < c) :
    IsTwoSidedSurface {x : EuclideanHalfSpace 3 | x.1 0 = c} := by
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h := isTwoSidedSurface_setOf (F := fun x => ℓ x - c) (ℓ.contDiff.sub contDiff_const)
    fun x _ hx => ⟨EuclideanSpace.single 0 1, fun h0 => absurd (sub_eq_zero.1 hx)
      (h0.trans_ne hc.ne), ?_⟩
  · convert h using 3 with x
    exact sub_eq_zero.symm
  · rw [(ℓ.hasFDerivAt.sub_const c).fderiv]
    simp [ℓ]

/-- The boundary of a 3-manifold is not a properly embedded surface, unless it is empty. -/
theorem not_isTwoSidedSurface_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : ((𝓡∂ 3).boundary M).Nonempty) : ¬ IsTwoSidedSurface ((𝓡∂ 3).boundary M) := by
  rintro ⟨-, U, h, hU, hS, hh, -, hb⟩
  obtain ⟨x, hx⟩ := hM
  obtain ⟨v, hv, hv'⟩ := hb x hx hx
  have hxU : x ∈ U := (hS ▸ hx : x ∈ {x ∈ U | h x = 0}).1
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) h x :=
    (hh.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hle : Manifold.boundaryTangentSpace (𝓡∂ 3) x ≤
      LinearMap.ker (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x).toLinearMap := Submodule.span_le.2 ?_
  · exact hv' (hle hv)
  rintro _ ⟨ε, hε, p, hp, hpb, rfl, rfl⟩
  have hI : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hp' : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) p 0 := (hp.contMDiffAt hI).mdifferentiableAt (by simp)
  have h0 : h ∘ p =ᶠ[𝓝 0] fun _ => 0 :=
    eventually_of_mem hI fun t ht => (hS ▸ hpb t ht : p t ∈ {x ∈ U | h x = 0}).2
  have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ) (h ∘ p) 0 = 0 := by
    rw [h0.mfderiv_eq, mfderiv_const]
    rfl
  rw [mfderiv_comp (I' := 𝓡∂ 3) 0 hd hp'] at h1
  exact DFunLike.congr_fun h1 (1 : ℝ)

/-- A half of the half-plane `x₁ = 0`, without its edge, is not closed in the half-space, so it is not
a properly embedded surface. -/
theorem not_isTwoSidedSurface_openHalfPlane :
    ¬ IsTwoSidedSurface {x : EuclideanHalfSpace 3 | x.1 1 = 0 ∧ 0 < x.1 2} := by
  intro h
  let γ : ℝ → EuclideanHalfSpace 3 := fun t => ⟨t • EuclideanSpace.single 2 1, by simp⟩
  have hγ : Continuous γ := by
    unfold γ
    fun_prop
  have h1 : IsClosed (Ioi (0 : ℝ)) := by
    convert h.isClosed.preimage hγ using 1
    ext t
    simp [γ]
  have h2 := h1.closure_eq
  rw [closure_Ioi] at h2
  exact lt_irrefl (0 : ℝ) (h2.le self_mem_Ici)

/-- A two-sided surface has no interior. -/
theorem interior_eq_empty {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (hS : IsTwoSidedSurface S) : interior S = ∅ := by
  obtain ⟨-, U, h, -, rfl, -, hreg, -⟩ := hS
  refine eq_empty_of_forall_notMem fun x hx => hreg x (interior_subset hx) ?_
  have h0 : h =ᶠ[𝓝 x] fun _ => 0 := mem_of_superset (mem_interior_iff_mem_nhds.1 hx) fun y hy => hy.2
  rw [h0.mfderiv_eq, mfderiv_const]
  rfl

end Published2.TwoSidedSurface.Sanity
