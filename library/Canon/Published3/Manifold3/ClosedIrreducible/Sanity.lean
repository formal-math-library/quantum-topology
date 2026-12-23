/-
Tests for closed orientable irreducible 3-manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Topology.MappingTorus.Isotopy
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold3.WeakReducibility
import Canon.Published2.HomologySphere
import Canon.Published3.Manifold3.ClosedIrreducible

/-!
# Tests for `Published3.IsClosedIrreducible`

* The 3-sphere and the 3-torus are closed, orientable and irreducible.
* The product of a circle and a sphere is not irreducible, and the torus bundle with the monodromy
  `(a, b) ↦ (a, b⁻¹)` is not orientable.  The solid torus has a boundary, and `ℝ³` is not compact.
* The property is invariant under homeomorphisms, and splits into that of a closed, connected,
  orientable 3-manifold and irreducibility.
* A closed Haken manifold is one with a closed incompressible surface.
-/

namespace Published3

open Manifold3
open scoped Manifold ContDiff

/-- A space homeomorphic to a closed irreducible 3-manifold is one. -/
theorem IsClosedIrreducible.of_homeomorph {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (h : IsClosedIrreducible M) (e : M ≃ₜ N) : IsClosedIrreducible N where
  isClosedManifold := h.isClosedManifold.of_homeomorph e
  connectedSpace := have := h.connectedSpace; e.surjective.connectedSpace e.continuous
  orientable := h.orientable.elim fun o => NormalSurfaces.nonempty_orientation_of_homeomorph e o
  isIrreducible := h.isIrreducible.of_homeomorph e

/-- The property is that of a closed, connected, orientable 3-manifold together with
irreducibility. -/
theorem isClosedIrreducible_iff_isClosedOrientable {M : Type*} [TopologicalSpace M] :
    IsClosedIrreducible M ↔
      Published2.HomologySphere.IsClosedOrientableThreeManifold M ∧ IsIrreducible M :=
  ⟨fun h => ⟨⟨h.isClosedManifold, h.connectedSpace, h.orientable⟩, h.isIrreducible⟩,
    fun h => ⟨h.1.isClosedManifold, h.1.connectedSpace, h.1.orientable, h.2⟩⟩

/-- For a compact smooth 3-manifold without boundary it remains to check that it is connected,
orientable and irreducible. -/
theorem isClosedIrreducible_iff {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    [BoundarylessManifold (𝓡∂ 3) M] :
    IsClosedIrreducible M ↔
      ConnectedSpace M ∧ Manifold.IsOrientableB (𝓡∂ 3) M ∧ IsIrreducible M := by
  have ho := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡∂ 3) (M := M)
  rw [finrank_euclideanSpace_fin] at ho
  rw [ho]
  exact ⟨fun h => ⟨h.connectedSpace, h.orientable, h.isIrreducible⟩, fun h =>
    ⟨TopManifold.isClosedManifold_iff_boundarylessManifold.2 inferInstance, h.1, h.2.1, h.2.2⟩⟩

/-- A smooth closed 3-manifold is Haken if it is orientable, irreducible and contains a closed
incompressible surface. -/
theorem isClosedHaken_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] :
    IsClosedHaken M ↔ IsClosedIrreducible M ∧ ∃ S : Set M, IsClosedIncompressibleSurface S := by
  have ho := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := M)
  rw [finrank_euclideanSpace_fin] at ho
  constructor
  · rintro ⟨hc, hconn, hor, hirr, hS⟩
    exact ⟨⟨TopManifold.isClosedManifold_iff_nonempty_chartedSpace.2
      ⟨hc, inferInstance, ⟨inferInstance⟩⟩, hconn, ho.1 hor, hirr⟩, hS⟩
  · rintro ⟨⟨hM, hconn, hor, hirr⟩, hS⟩
    exact ⟨hM.1, hconn, ho.2 hor, hirr, hS⟩

/-- The 3-sphere is irreducible. -/
theorem isClosedIrreducible_threeSphere : IsClosedIrreducible ThreeSphere :=
  isClosedIrreducible_iff.2
    ⟨ThreeSphere.connectedSpace, ThreeSphere.isOrientable, ThreeSphere.isIrreducible⟩

/-- The 3-torus is irreducible. -/
theorem isClosedIrreducible_threeTorus : IsClosedIrreducible ThreeTorus :=
  isClosedIrreducible_iff.2
    ⟨inferInstance, ThreeTorus.isOrientable, ThreeTorus.isIrreducible⟩

/-- The spheres of the product `S¹ × S²` bound no balls. -/
theorem not_isClosedIrreducible_circle_sphere :
    ¬ IsClosedIrreducible (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
  CircleSphere.not_isIrreducible (h.of_homeomorph CircleSphere.toProd.symm).isIrreducible

/-- The torus bundle with a reflection as monodromy is irreducible but not orientable. -/
theorem not_isClosedIrreducible_mappingTorus :
    ¬ IsClosedIrreducible
      (MappingTorusB ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))) := fun h => by
  have := ReflectionTorusBundle.boundarylessManifold
  have hp := ReflectionTorusBundle.isPresentation_proj.conj_homeomorph
    Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm
  exact ReflectionTorusBundle.not_isOrientable (isClosedIrreducible_iff.1
    (h.of_homeomorph ((MappingTorusB.isPresentation_mk _).homeomorph hp))).2.1

/-- The solid torus is irreducible and orientable but has a boundary. -/
theorem not_isClosedIrreducible_solidTorus : ¬ IsClosedIrreducible SolidTorus := fun h => by
  have := TopManifold.isClosedManifold_iff_boundarylessManifold.1 h.isClosedManifold
  have hp : SolidTorus.toComplexModel.symm (⟨1, by simp⟩, 1) ∈ (𝓡∂ 3).boundary SolidTorus := by
    rw [SolidTorus.boundary_eq, Set.mem_ofPred, ← SolidTorus.norm_toComplexModel_fst]
    simp
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
  exact hp

/-- Space is irreducible and orientable but not compact. -/
theorem not_isClosedIrreducible_euclideanSpace :
    ¬ IsClosedIrreducible (EuclideanSpace ℝ (Fin 3)) := fun h =>
  TopManifold.not_isClosedManifold_euclideanSpace h.isClosedManifold

/-- The empty space is not connected. -/
theorem not_isClosedIrreducible_empty : ¬ IsClosedIrreducible Empty := fun h =>
  h.connectedSpace.toNonempty.elim Empty.elim

end Published3
