/-
Tests for hyperbolic space and its open subsets as hyperbolic manifolds.
-/
import Canon.Lemmas.Links3.Hyperbolic.LocalIsometry
import Canon.Published3.Hyperbolic.SpaceStructure

/-!
# Tests for hyperbolic space as a hyperbolic manifold

* The charts of hyperbolic space are exactly the local isometries: the maps that preserve the
  distance near each point. The identity and all isometries are charts; the homeomorphism
  `x ↦ xₙ x` of the upper half-space is not.
* The structure is the only one of which the identity is a chart.
* The same holds for an open subset, with its inclusion in the place of the identity. A chart of
  hyperbolic space restricts to a chart of the open subset.
-/

namespace Published3.Hyperbolic

open Topology _root_.Hyperbolic

section Space

/-- The identity of hyperbolic space is a chart. -/
theorem refl_mem_spaceStructure (d : ℕ) : .refl (Space d) ∈ (spaceStructure d).atlas :=
  fun _ _ => ⟨1, .of_forall fun _ => rfl⟩

variable {d : ℕ}

/-- Every isometry of hyperbolic space is a chart. -/
theorem isometryEquiv_mem_spaceStructure (g : Space d ≃ᵢ Space d) :
    g.toHomeomorph.toOpenPartialHomeomorph ∈ (spaceStructure d).atlas :=
  fun _ _ => ⟨g, .of_forall fun _ => rfl⟩

/-- The structure is the only hyperbolic structure of which the identity is a chart. -/
theorem eq_spaceStructure {T : ManifoldStructure d (Space d)}
    (hT : .refl (Space d) ∈ T.atlas) : T = spaceStructure d :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun φ hφ x hx =>
    T.compatible _ hT φ hφ x ⟨Set.mem_univ x, hx⟩

/-- The charts of hyperbolic space are the local isometries: the homeomorphisms between open
subsets that preserve the distance near each point. -/
theorem mem_spaceStructure_iff {φ : OpenPartialHomeomorph (Space d) (Space d)} :
    φ ∈ (spaceStructure d).atlas ↔
      ∀ x ∈ φ.source, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist (φ y) (φ z) = dist y z := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨g, hg⟩ := h x hx
    refine ⟨_, hg, fun y hy z hz => ?_⟩
    rw [show φ y = g y from hy, show φ z = g z from hz, g.dist_eq]
  · obtain ⟨U, hU, hφ⟩ := h x hx
    exact exists_isometryEquiv_eventually_eq hU hφ

/-- The homeomorphism `x ↦ xₙ x` of the upper half-space is not a chart of hyperbolic space. -/
theorem heightScale_notMem_spaceStructure (n : ℕ) :
    (heightScale n).toOpenPartialHomeomorph ∉ (spaceStructure (n + 1)).atlas := by
  intro h
  have x : HalfSpaceModel n := ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
  obtain ⟨U, hU, hφ⟩ := mem_spaceStructure_iff.1 h x (Set.mem_univ _)
  obtain ⟨y, hy, hne⟩ := exists_dist_heightScale_ne hU
  exact hne (hφ x (mem_of_mem_nhds hU) y hy)

end Space

section Open

/-- The inclusion of a nonempty open subset is a chart. -/
theorem subtypeCoe_mem_openStructure (d : ℕ) (U : TopologicalSpace.Opens (Space d))
    (hU : Nonempty U) : U.openPartialHomeomorphSubtypeCoe hU ∈ (openStructure U).atlas :=
  fun _ _ => ⟨1, .of_forall fun _ => rfl⟩

variable {d : ℕ} {U : TopologicalSpace.Opens (Space d)}

/-- The structure of a nonempty open subset is the only one of which the inclusion is a chart. -/
theorem eq_openStructure (hU : Nonempty U) {T : ManifoldStructure d U}
    (hT : U.openPartialHomeomorphSubtypeCoe hU ∈ T.atlas) : T = openStructure U :=
  ManifoldStructure.eq_of_atlas_subset_atlas fun φ hφ x hx =>
    T.compatible _ hT φ hφ x ⟨Set.mem_univ x, hx⟩

/-- A chart of hyperbolic space restricts to a chart of the open subset. -/
theorem trans_mem_openStructure (hU : Nonempty U) {φ : OpenPartialHomeomorph (Space d) (Space d)}
    (hφ : φ ∈ (spaceStructure d).atlas) :
    (U.openPartialHomeomorphSubtypeCoe hU).trans φ ∈ (openStructure U).atlas := by
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  obtain ⟨g, hg⟩ := hφ x hx.2
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

/-- Every chart of the open subset preserves the distance near each point. -/
theorem dist_eq_of_mem_openStructure {φ : OpenPartialHomeomorph U (Space d)}
    (hφ : φ ∈ (openStructure U).atlas) {x : U} (hx : x ∈ φ.source) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, dist (φ y) (φ z) = dist y z := by
  obtain ⟨g, hg⟩ := hφ x hx
  refine ⟨_, hg, fun y hy z hz => ?_⟩
  rw [show φ y = g y from hy, show φ z = g z from hz, g.dist_eq]
  rfl

end Open

/-- On a nonempty open subset of the upper half-space the homeomorphism `x ↦ xₙ x` is not a
chart. -/
theorem heightScale_notMem_openStructure {n : ℕ} {U : TopologicalSpace.Opens (Space (n + 1))}
    (hU : Nonempty U) :
    (U.openPartialHomeomorphSubtypeCoe hU).trans (heightScale n).toOpenPartialHomeomorph ∉
      (openStructure U).atlas := by
  intro h
  obtain ⟨x⟩ := hU
  obtain ⟨V, hV, hφ⟩ := dist_eq_of_mem_openStructure h (x := x) (by simp)
  obtain ⟨_, ⟨y, hy, rfl⟩, hne⟩ := exists_dist_heightScale_ne
    (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hV)
  exact hne (hφ x (mem_of_mem_nhds hV) y hy)

end Published3.Hyperbolic
