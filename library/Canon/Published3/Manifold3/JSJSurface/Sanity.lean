/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Manifold3.JSJSurface
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Topology.MappingTorus.Isotopy
import Canon.Manifold3.TorusDecomposition.Sanity

/-!
# Tests of the union of the JSJ tori

A Seifert fibred or atoroidal manifold has no JSJ tori; so the coordinate torus of the 3-torus is
superfluous, although it cuts the 3-torus into a thickened torus.  The notion is meant for
orientable manifolds, for which alone Seifert fibrations are defined here.  So the torus bundle of a
reflection of the torus, which is not orientable and lies outside that setting, has a fibre for JSJ
torus.
-/

namespace Published3.JSJSurfaceSanity

open Manifold3 Manifold3.TorusDecompositionSanity Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If no torus is needed, then there are no JSJ tori. -/
theorem isJSJSurface_iff_eq_empty (h : IsTorusDecomposition I (∅ : Set (Set M))) (F : Set M) :
    IsJSJSurface I F ↔ F = ∅ := by
  constructor
  · rintro ⟨𝒯, h𝒯, rfl⟩
    rw [← h𝒯.eq_of_subset h (empty_subset 𝒯), sUnion_empty]
  · rintro rfl
    exact ⟨∅, ⟨h, fun 𝒮 _ _ => empty_subset 𝒮⟩, sUnion_empty⟩

/-- A single torus is the only JSJ torus if it cuts the manifold into good pieces and the manifold
is not good itself. -/
theorem isJSJSurface_of_singleton {T : Set M} (h : IsTorusDecomposition I {T})
    (h0 : ¬ IsTorusDecomposition I (∅ : Set (Set M))) : IsJSJSurface I T := by
  refine ⟨{T}, ⟨h, fun 𝒮 h𝒮 hle => ?_⟩, sUnion_singleton T⟩
  rcases subset_singleton_iff_eq.1 hle with rfl | rfl
  · exact absurd h𝒮 h0
  · exact subset_rfl

end General

/-- The 3-torus is Seifert fibred and has no JSJ tori. -/
theorem isJSJSurface_torus3_iff (F : Set ((Circle × Circle) × Circle)) :
    IsJSJSurface (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) F ↔ F = ∅ :=
  isJSJSurface_iff_eq_empty
    ((isTorusDecomposition_empty_iff _).2 (Or.inl nonempty_seifertFibration_torus3)) F

/-- Non-example: the coordinate torus of the 3-torus is superfluous.  It is incompressible and cuts
the 3-torus into a thickened torus. -/
theorem not_isJSJSurface_coordinateTorus :
    IsTorusDecomposition threeTorusModel {coordinateTorus} ∧
      ¬ IsJSJSurface threeTorusModel coordinateTorus :=
  ⟨isTorusDecomposition_coordinateTorus, fun h => by
    have h1 : ((1, 1), 1) ∈ coordinateTorus := rfl
    rw [(isJSJSurface_torus3_iff _).1 h] at h1
    exact h1⟩

/-- The closed ball is atoroidal and has no JSJ tori. -/
theorem isJSJSurface_ball_iff (F : Set (Manifold.ClosedBall 3)) :
    IsJSJSurface (𝓡∂ 3) F ↔ F = ∅ :=
  isJSJSurface_iff_eq_empty isTorusDecomposition_empty_ball F

/-- The torus bundle of the reflection is neither Seifert fibred nor atoroidal. -/
theorem not_isTorusDecomposition_empty_reflectionBundle :
    ¬ IsTorusDecomposition bundleModel (∅ : Set (Set reflectionBundle)) := by
  have h := ReflectionTorusBundle.isPresentation_proj
  have h' := isPresentation_bundleMk.conj_homeomorph
    Manifold.TorusOverHalfSpace.ofProd.toHomeomorph
  obtain ⟨e⟩ : Nonempty (reflectionBundle ≃ₜ ReflectionTorusBundle) :=
    ⟨h'.homeomorph h⟩
  have := ReflectionTorusBundle.connectedSpace
  have := e.symm.surjective.connectedSpace e.symm.continuous
  have h0 := not_isTorusDecomposition_empty_bundle
  rw [isTorusDecomposition_empty_iff] at h0 ⊢
  exact fun h1 => h0 (h1.imp (fun ⟨S⟩ => ⟨S.map e⟩) fun h => IsAtoroidal.of_homeomorph h e)

/-- Outside the setting of orientable manifolds: the fibre of the torus bundle of the reflection is
its only JSJ torus. -/
theorem isJSJSurface_fibreTorus : IsJSJSurface bundleModel fibreTorus :=
  isJSJSurface_of_singleton isTorusDecomposition_fibreTorus
    not_isTorusDecomposition_empty_reflectionBundle

end Published3.JSJSurfaceSanity
