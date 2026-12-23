/-
The double of a listed surface is a closed orientable surface.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopOrientation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.DoubleOrientationExists
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Surface.ConjugacyProblem.Proofs.Algorithm
import Canon.Surface.ConjugacyProblem.Proofs.Double.Boundary

/-!
# The double of a listed surface

A closed connected surface with an orientation of local homology has a type: it is smoothable and
smoothly orientable.  The double of a compact oriented surface along its boundary is such a
surface, and so is an oriented surface without boundary.

## Main results

* `NormalSurfaces.Conjugacy.exists_isOfType_of_rOrientation`: closed oriented surfaces have types.
* `NormalSurfaces.Conjugacy.exists_isOfType_listedDouble`: the double of a listed surface.
-/

open Set Topology Canon Surface Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.Conjugacy

/-- **A closed connected surface with an orientation of local homology has a type.** -/
theorem exists_isOfType_of_rOrientation {N : Type} [TopologicalSpace N] [ConnectedSpace N]
    (hN : TopManifold.IsClosedManifold 2 N) (ρ : TopManifold.ROrientation ℤ 2 N) :
    ∃ G, IsOfType N G 0 0 := by
  have hN' := hN.toOther
  have := hN'.compactSpace
  have := hN'.t2Space
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hN'.interior_eq_univ
  let := cs
  have : IsManifold (𝓡 2) ∞ N := hcs
  have : IsManifold (𝓡 2) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have hB : Manifold.IsOrientableB (𝓡 2) N := Manifold.isOrientableB_iff_nonempty_rOrientation.2
    (by rw [finrank_euclideanSpace_fin]; exact ⟨ρ⟩)
  obtain ⟨o⟩ := hB
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  obtain ⟨G, hG⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent o x
  exact ⟨G, hG.of_homeomorph ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ
    x)).trans (Homeomorph.Set.univ N))⟩

/-- An orientation gives the complement of the boundary an orientation over the integers. -/
theorem nonempty_rOrientation_compl_boundary {M : Type} [TopologicalSpace M]
    (o : TopManifold.Orientation 2 M) :
    Nonempty (TopManifold.ROrientation ℤ 2 ↥(TopManifold.boundary 2 M)ᶜ) := by
  have key : ∀ s : Set M, s = TopManifold.manifoldInterior 2 M →
      Nonempty (TopManifold.ROrientation ℤ 2 s) := by
    rintro s rfl
    refine ⟨⟨o.toFun, fun x => ?_⟩⟩
    obtain ⟨V, hV, hxV, z, hz⟩ := KneserMilnor.isLocallyConsistent_orientation o x
    exact ⟨V, hV, hxV, z, fun y hy => by rw [hz y hy]; exact (o.toFun y).span_eq_top, hz⟩
  exact key _ (Set.ext fun x => ⟨fun hx => fun {_} => hx, fun hx => hx⟩)

/-- **The double of a listed surface is a closed orientable surface**: two copies glued along the
rim, or one copy when there is no rim. -/
theorem exists_isOfType_listedDouble {c : ℕ × List (List ℕ)} (hc : IsListedSurface c) :
    ∃ G, IsOfType (ListedDouble c) G 0 0 := by
  obtain ⟨hM, hconn, ⟨o⟩⟩ := hc
  have hcpt : CompactSpace (tetrahedraSpace c) := compactSpace_tetrahedraSpace (d := c)
  obtain ⟨μ⟩ := nonempty_rOrientation_compl_boundary o
  by_cases hrim : rimPairs c = []
  · have hb := boundary_eq_empty_of_rimPairs hM hrim
    obtain ⟨e, -⟩ := exists_homeomorph_of_rimPairs_eq_nil hrim
    obtain ⟨ρ⟩ : Nonempty (TopManifold.ROrientation ℤ 2 (tetrahedraSpace c)) := by
      have key : ∀ s : Set (tetrahedraSpace c), s = univ →
          TopManifold.ROrientation ℤ 2 s → Nonempty (TopManifold.ROrientation ℤ 2
            (tetrahedraSpace c)) := by
        rintro s rfl μ
        exact TopManifold.ROrientation.nonempty_of_homeomorph (Homeomorph.Set.univ _) μ
      exact key _ (by rw [hb, compl_empty]) μ
    obtain ⟨G, hG⟩ := exists_isOfType_of_rOrientation
      (TopManifold.isClosedManifold_iff_isTopologicalManifold.2 ⟨hM, hcpt, hb⟩) ρ
    exact ⟨G, hG.of_homeomorph e⟩
  · obtain ⟨h₁, h₂, hcov, hj⟩ := isGluedDouble_sideEmb hM hrim
    have := hM.t2Space
    obtain ⟨ν, -⟩ := TopManifold.ROrientation.exists_of_glued hM.exists_halfSpace_chart h₁ h₂
      hcov hj (h₁.continuous.comp continuous_subtype_val)
      (h₁.injective.comp Subtype.val_injective) (h₂.continuous.comp continuous_subtype_val)
      (h₂.injective.comp Subtype.val_injective) μ
    have : ConnectedSpace (ListedDouble c) := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hrim
      obtain ⟨i, j, -, -, he⟩ := (isRimPair_iff hM).1 (List.mem_filter.1 hp).2
      obtain ⟨h2, t, ht, het⟩ := TriangleSurface.mem_edges.1
        (TriangleSurface.boundary_subset_edges he)
      have hi : unitVertex i ∈ tetrahedraSpace c := space_listComplex c ▸
        (listComplex c).convexHull_subset_space ((mem_topFaces _).1 ht).1
          (subset_convexHull ℝ _ (het (Finset.mem_insert_self _ _)))
      have hx : (⟨_, hi⟩ : tetrahedraSpace c) ∈ TopManifold.boundary 2 (tetrahedraSpace c) :=
        (mem_boundary_iff_mem_edge hM _).2
          ⟨_, he, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩
      refine connectedSpace_iff_univ.2 (hcov ▸ IsConnected.union
        ⟨_, mem_range_self ⟨_, hi⟩, ⟨_, ((hj _ _).2 ⟨rfl, hx⟩).symm⟩⟩
        (isConnected_range h₁.continuous) (isConnected_range h₂.continuous))
    exact exists_isOfType_of_rOrientation
      (TopManifold.isClosedManifold_of_glued hM h₁ h₂ hcov hj) ν

end NormalSurfaces.Conjugacy
