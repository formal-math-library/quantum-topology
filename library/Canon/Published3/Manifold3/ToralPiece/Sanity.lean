/-
Tests for irreducible 3-manifolds bounded by incompressible tori.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ExteriorOrientable
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.TrefoilBoundaryTorus
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Links3.Manifold3.ThickenedTorusPiece
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.ToroidalBoundary.Sanity
import Canon.Published3.Manifold3.ToralPiece

/-!
# Tests for `Published3.IsToralPiece`

* `isToralPiece_sphere`: the 3-sphere, which has no boundary.
* `isToralPiece_thickenedTorus`: the thickened torus `(S¹ × S¹) × [0, 1]`.
* `isToralPiece_exterior_trefoil`: the exterior of the trefoil, whose boundary torus is
  incompressible.
* `not_isToralPiece_solidTorus`: the solid torus, the exterior of the unknot, is none: a meridian
  disc compresses its boundary torus.
* `not_isToralPiece_closedBall`: the closed ball is none, since its boundary is a sphere.
* `IsToralPiece.of_homeomorph`: the property is invariant under homeomorphisms.
-/

namespace Published3

open Set Metric Topology Manifold3
open scoped Manifold

/-- The 3-sphere is a toral piece. -/
theorem isToralPiece_sphere : IsToralPiece (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hb : TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ∅ :=
    TopManifold.boundary_eq_empty_of_chartedSpace
  have : IsEmpty ↥(TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨fun x => by simpa [hb] using x.2⟩
  have ho := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) |>.1 ⟨Manifold.sphereOrientation 3⟩
  rw [finrank_euclideanSpace_fin] at ho
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact ⟨inferInstance, isConnected_iff_connectedSpace.1 (isConnected_sphere hr 0 zero_le_one),
    TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩, ho,
    fun _ hc => exists_ball_of_bicollar_sphere hc, ⟨0, ⟨Homeomorph.empty⟩⟩,
    fun x => isEmptyElim x⟩

/-- The thickened torus is a toral piece. -/
theorem isToralPiece_thickenedTorus : IsToralPiece ((Circle × Circle) × unitInterval) :=
  ⟨inferInstance, inferInstance, TopManifold.isTopologicalManifold_torus.prod_one
    TopManifold.isTopologicalManifold_unitInterval, nonempty_orientation_thickenedTorus,
    isIrreducible_thickenedTorus, hasToroidalBoundary_thickenedTorus,
    isPi1Injective_boundary_thickenedTorus⟩

/-- The exterior of the trefoil is a toral piece. -/
theorem isToralPiece_exterior_trefoil (k : ℤ) :
    IsToralPiece ↥(Knot.TorusKnotTube.tube 2 3 (by decide) k).exterior := by
  let T := Knot.TorusKnotTube.tube 2 3 (by decide) k
  have := Knot.Link.pathConnectedSpace_complement_sphere (Knot.torusKnot 2 3 (by decide))
  have := T.pathConnectedSpace_exterior
  have hT : IsPreconnected T.openTube := by
    have : T.openTube = T 0 '' (univ ×ˢ ball (0 : ℂ) 1) := by
      unfold Knot.Tube.openTube
      exact iSup_unique _
    rw [this]
    exact (isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected).image _
      (T.contMDiff 0).continuous.continuousOn
  exact ⟨isCompact_iff_compactSpace.1 T.isCompact_exterior, inferInstance,
    T.isTopologicalManifold_exterior, T.nonempty_orientation_exterior,
    fun _ hc => exists_ball_of_bicollar_compl_of_isPreconnected hT hc,
    ⟨1, ⟨T.boundaryTorusHomeomorph.symm.trans (Homeomorph.uniqueProd _ _).symm⟩⟩,
    Knot.TorusKnotTube.isPi1Injective_boundary_exterior_two_three (by decide) k⟩

/-- A space homeomorphic to a toral piece is a toral piece. -/
theorem IsToralPiece.of_homeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (h : IsToralPiece M) (e : M ≃ₜ N) : IsToralPiece N := by
  obtain ⟨h1, h2, h3, ⟨o⟩, h5, h6, h7⟩ := h
  refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, h3.of_homeomorph e,
    NormalSurfaces.nonempty_orientation_of_homeomorph e o, h5.of_homeomorph e, h6.of_homeomorph e,
    ?_⟩
  rw [← TopManifold.image_boundary e]
  exact h7.image e

/-- The solid torus is not a toral piece: a meridian disc compresses its boundary torus. -/
theorem not_isToralPiece_solidTorus : ¬ IsToralPiece (closedBall (0 : ℂ) 1 × Circle) := fun h => by
  have h1 := h.2.2.2.2.2.2
  rw [TopManifold.boundary_solidTorus] at h1
  exact SolidTorus.not_isLoopContractible_boundary h1.isLoopContractible

/-- The closed ball is not a toral piece: its boundary is a sphere. -/
theorem not_isToralPiece_closedBall :
    ¬ IsToralPiece (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
  not_hasToroidalBoundary_closedBall h.2.2.2.2.2.1

end Published3
