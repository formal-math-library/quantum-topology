/-
Tests for boundary π₁-injective surfaces.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.BoundaryIncompressiblePath
import Canon.Lemmas.Manifold3.DiscWithCore
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Manifold3.BoundaryIncompressible.Sanity
import Canon.Published2.ThreeManifold.BoundaryInjective

/-!
# Tests for `Published2.ThreeManifold.IsBoundaryPi1Injective`

* Links: a boundary π₁-injective surface is boundary-incompressible; for a properly embedded
  surface the condition is the one relative to the boundary of the ambient manifold.
* Examples: the meridian disc of the solid torus, a vertical annulus of the thickened torus, every
  closed surface.
* Non-examples: the diameter annulus and the Möbius band of the solid torus, though they are
  π₁-injective; a disc with a circle attached, which shows that paths are tested and not only
  embedded arcs.
* Invariance under homeomorphisms.
-/

namespace Published2.ThreeManifold.BoundaryInjectiveSanity

open Set Metric Topology Manifold3

variable {M : Type*} [TopologicalSpace M]

/-! ### Links -/

/-- A boundary π₁-injective surface is boundary-incompressible. -/
theorem IsBoundaryPi1Injective.isBoundaryIncompressible {S : Set M}
    (h : IsBoundaryPi1Injective S) : IsBoundaryIncompressible S :=
  isBoundaryIncompressible_of_forall_path fun x y α hx hy ⟨β, hβ, hαβ⟩ =>
    h x y α hx hy ⟨β, fun t => hβ ⟨t, rfl⟩, hαβ⟩

/-- If the boundary of the surface is its part on the boundary of the 3-manifold, as for a properly
embedded surface, then the condition is the one relative to that boundary. -/
theorem isBoundaryPi1Injective_iff_rel {S : Set M}
    (hS : TopManifold.boundary 2 S = Subtype.val ⁻¹' TopManifold.boundary 3 M) :
    IsBoundaryPi1Injective S ↔ IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S := by
  simp only [IsBoundaryPi1Injective, IsBoundaryIncompressibleRel, hS, mem_preimage, range_subset_iff]

/-! ### Examples -/

/-- The meridian disc of the solid torus. -/
theorem isBoundaryPi1Injective_spanningDisc : IsBoundaryPi1Injective SolidTorus.spanningDisc := by
  refine (isBoundaryPi1Injective_iff_rel (isProperSubmanifold_meridianDisc 1).boundary_subtype).2 ?_
  rw [TopManifold.boundary_solidTorus]
  exact SolidTorus.isBoundaryIncompressibleRel_spanningDisc

/-- The vertical annulus `{1} × S¹ × [0, 1]` of the thickened torus. -/
theorem isBoundaryPi1Injective_verticalAnnulus :
    IsBoundaryPi1Injective {p : (Circle × Circle) × unitInterval | p.1.1 = 1} := by
  refine (isBoundaryPi1Injective_iff_rel ?_).2 ?_ <;>
    rw [TopManifold.boundary_torus_prod_unitInterval]
  · exact boundary_verticalAnnulus
  · exact isBoundaryIncompressibleRel_of_retraction (fun p => ((1, p.1.2), p.2)) (by fun_prop)
      (fun _ => rfl) (fun p hp => Prod.ext (Prod.ext (Eq.symm hp) rfl) rfl) fun _ hp => hp

/-- A surface without boundary satisfies the condition. -/
theorem isBoundaryPi1Injective_of_boundary_eq_empty {S : Set M}
    (hS : TopManifold.boundary 2 S = ∅) : IsBoundaryPi1Injective S := fun x _ _ hx => by
  rw [hS] at hx
  exact hx.elim

/-! ### Non-examples -/

/-- The annulus `{(z, w) | re z = 0}` of the solid torus is injective on fundamental groups, but an
arc across it slides into the boundary torus. -/
theorem not_isBoundaryPi1Injective_diameterAnnulus :
    ¬ IsBoundaryPi1Injective BoundaryArcs.diameterAnnulus := fun h =>
  BoundaryArcs.not_isBoundaryIncompressible_diameterAnnulus
    (IsBoundaryPi1Injective.isBoundaryIncompressible h)

/-- The Möbius band of the solid torus: it has one boundary circle only, but an arc across it
slides into the boundary torus. -/
theorem not_isBoundaryPi1Injective_moebiusBand :
    ¬ IsBoundaryPi1Injective (moebiusBandIn (closedBall (0 : ℂ) 1)) := fun h =>
  not_isBoundaryIncompressible_moebiusBandIn_closedBall
    (IsBoundaryPi1Injective.isBoundaryIncompressible h)

/-- All paths are tested, and not only embedded arcs: the meridian disc with the core circle
attached at its centre is boundary-incompressible, but a path that runs once round the core circle
slides into the boundary torus. -/
theorem not_isBoundaryPi1Injective_discWithCore :
    IsBoundaryIncompressible DiscWithCore.discWithCore ∧
      ¬ IsBoundaryPi1Injective DiscWithCore.discWithCore := by
  refine ⟨isBoundaryIncompressible_iff_forall_path.2 fun _ _ α hα hx hy _ =>
    DiscWithCore.exists_path_boundary_of_injective α hα.injective hx hy, fun h => ?_⟩
  obtain ⟨β, hβ, hαβ⟩ := DiscWithCore.exists_homotopic_boundary_coreLoop
  obtain ⟨γ, hγ, hαγ⟩ := h _ _ DiscWithCore.coreLoop DiscWithCore.rimPoint_mem_boundary
    DiscWithCore.rimPoint_mem_boundary ⟨β, fun t => hβ ⟨t, rfl⟩, hαβ⟩
  exact DiscWithCore.not_homotopic_coreLoop γ
    (fun t => (DiscWithCore.boundary_discWithCore.subset (hγ t)).1) hαγ

/-! ### Invariance -/

/-- Homeomorphisms carry properly embedded boundary π₁-injective surfaces to such surfaces. -/
theorem IsBoundaryPi1Injective.image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h : IsBoundaryPi1Injective S) :
    IsBoundaryPi1Injective (e '' S) :=
  (isBoundaryPi1Injective_iff_rel (hS.image_homeomorph e).boundary_subtype).2
    (((isBoundaryPi1Injective_iff_rel hS.boundary_subtype).1 h).image_boundary e)

end Published2.ThreeManifold.BoundaryInjectiveSanity
