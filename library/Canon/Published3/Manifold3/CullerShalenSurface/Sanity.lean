/-
Tests for the essential surfaces of Culler and Shalen.
-/
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.ParallelLevels
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Manifold3.EssentialSystem
import Canon.Published3.Manifold3.CullerShalenSurface

/-!
# Tests for `Published3.IsCullerShalenSurface`

* the reading for a connected surface, invariance under homeomorphisms, and the relation to the
  essential systems, which have no 2-spheres: in an irreducible manifold no component is one;
* examples: the torus of the 3-torus, the meridian disc of the solid torus, and the 2-sphere of
  `S¹ × S²`, which is no essential system;
* non-examples, each failing one condition: the empty set, a plane of `ℝ³`, a Möbius band, a
  compressible torus, a sphere that bounds a ball, a torus parallel to the boundary, and three
  parallel tori.
-/

namespace Published3.CullerShalenSurfaceSanity

open Manifold3 Set Metric
open scoped Manifold

/-- The unit sphere of `ℝ³` is connected. -/
theorem isConnected_unitSphere : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
    zero_le_one

section General

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- For a connected surface the conditions are conditions on the surface itself. -/
theorem iff_of_isConnected (hS : IsConnected S) :
    IsCullerShalenSurface S ↔ IsCompact S ∧ TopManifold.IsProperSubmanifold 3 2 S ∧ IsTwoSided S ∧
      IsPi1Injective S ∧ ¬ BoundsBall S ∧ ¬ IsBoundaryParallel S := by
  obtain ⟨s, hs⟩ := hS.nonempty
  have h : ∀ s ∈ S, connectedComponentIn S s = S := fun s hs =>
    hS.isPreconnected.connectedComponentIn hs
  constructor
  · rintro ⟨-, h1, h2, h3, h4⟩
    have h5 := h4 s hs
    rw [h s hs] at h5
    exact ⟨h1, h2, h3, h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨s, hs⟩, h1, h2, h3, fun t ht => ?_⟩
    rw [h t ht]
    exact h4

/-- Homeomorphisms of the ambient space preserve these surfaces. -/
theorem image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) (h : IsCullerShalenSurface S) :
    IsCullerShalenSurface (e '' S) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.image e, h2.image e.continuous, (TopManifold.isProperSubmanifold_image_homeomorph e).2
    h3,
    h4.image_homeomorph e, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [← e.image_connectedComponentIn hs, Transport.boundsBall_image_iff,
    isBoundaryParallel_image_iff]
  exact ⟨(h5 s hs).1.image e, (h5 s hs).2⟩

/-- A compact essential system whose components are injective on fundamental groups, as they are by
the loop theorem, is such a surface. -/
theorem of_isEssentialSystem (h : IsEssentialSystem S) (hc : IsCompact S)
    (hπ : ∀ s ∈ S, IsPi1Injective (connectedComponentIn S s)) : IsCullerShalenSurface S :=
  ⟨h.2.1, hc, h.1, h.2.2.1, fun s hs => ⟨hπ s hs, fun hb =>
    (h.2.2.2 s hs).2.1 (Slice.nonempty_homeomorph_sphere_of_boundsBall hb), (h.2.2.2 s hs).2.2⟩⟩

/-- In an irreducible manifold no component is a 2-sphere. -/
theorem not_sphere_of_isIrreducible (hM : IsIrreducible M) (h : IsCullerShalenSurface S) {s : M}
    (hs : s ∈ S) :
    ¬ Nonempty (connectedComponentIn S s ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun ⟨e⟩ =>
  (h.2.2.2.2 s hs).2.1 (hM.boundsBall_of_isTwoSided (h.2.2.2.1.connectedComponentIn h.2.2.1 s) e)

end General

section Examples

/-- **Slices.**  In the product of a closed connected surface `X` with the circle the surface
`X × {u}` is of this kind: the product retracts onto it, and does not end at it. -/
theorem slice {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source)
    (u : Circle) : IsCullerShalenSurface ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
  have hconn : IsConnected ((univ : Set X) ×ˢ ({u} : Set Circle)) :=
    isConnected_univ.prod isConnected_singleton
  refine (iff_of_isConnected hconn).2 ⟨isCompact_univ.prod isCompact_singleton,
    isProperSubmanifold_slice hX u, Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty
      (boundary_prod_circle_eq_empty hX) u, isPi1Injective_univ_prod_singleton X u,
    Slice.not_boundsBall_univ_prod_singleton X u, ?_⟩
  rw [isBoundaryParallel_iff_of_boundary_eq (boundary_prod_circle_eq_empty hX)]
  exact Slice.not_isBoundaryParallelRel_empty hconn.nonempty

/-- The torus `S¹ × S¹ × {1}` of the 3-torus. -/
theorem threeTorus :
    IsCullerShalenSurface ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) :=
  slice exists_chart_torus_plane 1

/-- The sphere `S² × {1}` of `S² × S¹`: a 2-sphere that bounds no ball counts. -/
theorem sphere_prod_circle : IsCullerShalenSurface
    ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({1} : Set Circle)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 isConnected_unitSphere
  exact slice exists_chart_sphere_plane 1

/-- The sphere of `S² × S¹` is no essential system in the sense of `Manifold3.IsEssentialSystem`. -/
theorem sphere_prod_circle_not_isEssentialSystem : ¬ IsEssentialSystem
    ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({1} : Set Circle)) := by
  have hconn : IsConnected
      ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ ({1} : Set Circle)) :=
    (connectedSpace_iff_univ.1 (isConnected_iff_connectedSpace.1 isConnected_unitSphere)).prod
      isConnected_singleton
  intro h
  obtain ⟨s, hs⟩ := hconn.nonempty
  have h1 := (h.2.2.2 s hs).2.1
  rw [hconn.isPreconnected.connectedComponentIn hs] at h1
  exact h1 ⟨Slice.univProdSingletonHomeomorph _ 1⟩

/-- The meridian disc `D² × {1}` of the solid torus: the surface may have boundary. -/
theorem solidTorus :
    IsCullerShalenSurface {p : closedBall (0 : ℂ) 1 × Circle | p.2 = 1} := by
  have := SolidTorus.contractibleSpace_spanningDisc
  refine (iff_of_isConnected (isConnected_iff_connectedSpace.2
    (inferInstanceAs (ConnectedSpace SolidTorus.spanningDisc)))).2
    ⟨SolidTorus.isCompact_spanningDisc, isProperSubmanifold_meridianDisc 1,
      isTwoSided_slice_circle _ 1, SolidTorus.isPi1Injective_spanningDisc, fun h => ?_, fun h =>
        SolidTorus.not_isBoundaryParallelRel_spanningDisc
          ((isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus).1 h)⟩
  exact not_nonempty_homeomorph_sphere_of_homeomorph_closedBall
    ⟨SolidTorus.spanningDiscHomeomorph⟩ (Slice.nonempty_homeomorph_sphere_of_boundsBall h)

end Examples

section NonExamples

/-- The empty set is no such surface: the existence of one is a condition on the manifold. -/
theorem not_empty {M : Type} [TopologicalSpace M] : ¬ IsCullerShalenSurface (∅ : Set M) := fun h =>
  h.1.ne_empty rfl

/-- The unit sphere of `ℝ³` bounds a ball. -/
theorem not_unitSphere : ¬ IsCullerShalenSurface (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  fun h => ((iff_of_isConnected isConnected_unitSphere).1 h).2.2.2.2.1 Slice.boundsBall_sphere

/-- The middle torus of the thickened torus is parallel to the boundary. -/
theorem not_middleTorus :
    ¬ IsCullerShalenSurface {p : (Circle × Circle) × unitInterval | (p.2 : ℝ) = 1 / 2} := by
  obtain ⟨c, hc, hT⟩ := LevelTorus.exists_collar_level_half (F := Circle × Circle)
  have hconn := (collaredTorus hc).2.2.1
  rw [hT] at hconn
  exact fun h => ((iff_of_isConnected hconn).1 h).2.2.2.2.2 LevelTorus.isBoundaryParallel_level_half

/-- Three parallel tori in the thickened torus: the middle one is parallel to the boundary, although
the three together are not. -/
theorem not_threeTori : ¬ IsCullerShalenSurface ParallelLevels.levels := by
  intro h
  have hs : (((1, 1), ⟨1 / 2, by norm_num, by norm_num⟩) : (Circle × Circle) × unitInterval) ∈
      {p : (Circle × Circle) × unitInterval | (p.2 : ℝ) = 1 / 2} := rfl
  have hsub : {p : (Circle × Circle) × unitInterval | (p.2 : ℝ) = 1 / 2} ⊆ ParallelLevels.levels :=
    fun p hp => Or.inr (Or.inl hp)
  have hcomp := (h.2.2.2.2 _ (hsub hs)).2.2
  obtain ⟨c, hc, hT⟩ := LevelTorus.exists_collar_level_half (F := Circle × Circle)
  have hconn := (collaredTorus hc).2.2.1
  rw [hT] at hconn
  refine hcomp ?_
  convert LevelTorus.isBoundaryParallel_level_half
  refine Subset.antisymm (fun p hp => ?_)
    (hconn.isPreconnected.subset_connectedComponentIn hs hsub)
  have h1 := ParallelLevels.height_eq_of_isPreconnected isPreconnected_connectedComponentIn
    continuousOn_id (fun q hq => connectedComponentIn_subset _ _ hq) hp
    (mem_connectedComponentIn (hsub hs))
  exact congrArg Subtype.val h1

/-- The standard torus of the open solid torus is compressible. -/
theorem not_standardTorus : ¬ IsCullerShalenSurface {p : ℂ × Circle | ‖p.1‖ = 1} := fun h =>
  StandardTorus.not_isLoopContractible
    ((iff_of_isConnected StandardTorus.isConnected).1 h).2.2.2.1.isLoopContractible

/-- The Möbius band of the solid torus is one-sided. -/
theorem not_moebiusBand : ¬ IsCullerShalenSurface (moebiusBandIn (closedBall (0 : ℂ) 1)) := fun h =>
  not_isTwoSided_moebiusBandIn_closedBall h.2.2.2.1

/-- A plane of `ℝ³` is not compact. -/
theorem not_plane : ¬ IsCullerShalenSurface (TopManifold.coordPlane 3 2) := fun h =>
  TopManifold.not_isCompact_coordPlane (n := 3) (k := 2) (by norm_num) h.2.1

end NonExamples

end Published3.CullerShalenSurfaceSanity
