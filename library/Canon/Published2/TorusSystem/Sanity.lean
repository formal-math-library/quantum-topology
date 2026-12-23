/-
Tests for systems of incompressible tori.
-/
import Canon.Lemmas.Manifold3.InnerTorusCollar
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Manifold3.VerticalAnnulus
import Canon.Manifold3.GeometricDecomposition
import Canon.Published2.TorusSystem

/-!
# Tests for systems of incompressible tori

Finitely many level tori of the thickened torus `T² × [0, 1]` are a system.  Infinitely many of
them, two tori that touch, a boundary torus, a vertical annulus and a compressible torus in a solid
torus are none.  The tori of a geometric decomposition are a system, and so is every part of a
system.
-/

namespace Published2.TorusSystem.Sanity

open Set Manifold3 Manifold3.ThickenedTorus

/-- Every part of a system of tori is a system of tori. -/
theorem isTorusSystem_subset {M : Type*} [TopologicalSpace M] {𝒯 𝒯' : Set (Set M)}
    (h : IsTorusSystem 𝒯) (h' : 𝒯' ⊆ 𝒯) : IsTorusSystem 𝒯' :=
  ⟨h.1.subset h', h.2.1.subset h', fun T hT => h.2.2 T (h' hT)⟩

/-- The tori of a geometric decomposition are a system. -/
theorem isTorusSystem_of_isGeometricDecomposition {M : Type*} [TopologicalSpace M]
    {𝒯 : Set (Set M)} (h : IsGeometricDecomposition 𝒯) : IsTorusSystem 𝒯 :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Finitely many tori `T² × {t}` with `0 < t < 1` are a system in the thickened torus. -/
theorem isTorusSystem_levelTorus {s : Set ℝ} (hs : s.Finite) (h : s ⊆ Ioo 0 1) :
    IsTorusSystem (levelTorus '' s) := by
  refine ⟨hs.image _, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ hne
    exact disjoint_graphTorus fun _ htt => hne (congrArg levelTorus htt)
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : ∀ _ : Circle, t ∈ Icc (0 : ℝ) 1 := fun _ => ⟨(h ht).1.le, (h ht).2.le⟩
    exact ⟨⟨graphTorusHomeomorph continuous_const ht'⟩,
      isTwoSided_graphTorus continuous_const fun _ => h ht,
      (isLoopIncompressible_graphTorus continuous_const ht').isIncompressible_of_torus
        isTopologicalManifold_annulus_prod_circle ⟨graphTorusHomeomorph continuous_const ht'⟩⟩

/-- Infinitely many level tori are no system. -/
theorem not_isTorusSystem_infinite : ¬ IsTorusSystem (levelTorus '' Icc (1 / 3) (2 / 3)) := fun h =>
  Icc_infinite (by norm_num : (1 / 3 : ℝ) < 2 / 3) (h.1.of_finite_image
    (injOn_levelTorus.mono (Icc_subset_Icc (by norm_num) (by norm_num))))

/-- Two tori that touch are no system. -/
theorem not_isTorusSystem_bump : ¬ IsTorusSystem {levelTorus (1 / 2), graphTorus bump} := fun h =>
  levelTorus_half_inter_graphTorus_bump_nonempty.ne_empty (disjoint_iff_inter_eq_empty.1
    (h.2.1 (mem_insert _ _) (mem_insert_of_mem _ rfl) levelTorus_half_ne_graphTorus_bump))

/-- A boundary torus is no system: it is not two-sided. -/
theorem not_isTorusSystem_boundary : ¬ IsTorusSystem {levelTorus 0} := fun h =>
  not_isTwoSided_levelTorus_zero (h.2.2 _ rfl).2.1

/-- A vertical annulus is no system: it is not a torus. -/
theorem not_isTorusSystem_annulus : ¬ IsTorusSystem {verticalAnnulus} := fun h =>
  isEmpty_homeomorph_verticalAnnulus.false (h.2.2 _ rfl).1.some

/-- The torus of radius `1 / 2` in a solid torus is no system: it is compressible. -/
theorem not_isTorusSystem_innerTorus : ¬ IsTorusSystem {InnerTorus.innerTorus} := fun h =>
  InnerTorus.not_isLoopIncompressible (h.2.2 _ rfl).2.2.2.2.2.2.2.2.2.2

end Published2.TorusSystem.Sanity
