/-
Tests for the stages of a hierarchy.
-/
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.TrefoilBoundaryTorus
import Canon.Lemmas.Links2.HakenStage.Ball
import Canon.Lemmas.Links2.HakenStage.SolidTorus
import Canon.Lemmas.Links2.HakenStage.ThickTorus
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.Manifold3.ThickenedTorusEnds
import Canon.Manifold3.Incompressible.Sanity
import Canon.Manifold3.Irreducible.Sanity
import Canon.Published2.HakenStage

/-!
# Tests for the stages of a hierarchy

* Examples: the thickened torus and the exterior of the trefoil.
* Non-examples: the solid torus, whose boundary is compressible; the ball, whose boundary is a
  sphere; the 3-torus, which has no boundary; two thickened tori, which are not connected.
* Properties: a loop of the boundary that bounds a singular disc bounds one in the boundary;
  homeomorphic spaces are stages together.
* Link: the boundary of a stage is an incompressible surface of the library.
-/

namespace Published2.HakenStage.Sanity

open Metric Set TopManifold Topology

/-- Example.  The thickened torus is a stage: its boundary consists of two incompressible tori. -/
theorem isStage_thickTorus : IsStage ((Circle × Circle) × unitInterval) := by
  refine ⟨inferInstance, inferInstance, isTopologicalManifold_torus.prod_one
    isTopologicalManifold_unitInterval, isIrreducible_thickTorus, ?_, ?_, ?_⟩
  · rw [boundary_torus_prod_unitInterval]
    exact ⟨(1, 0), Or.inl rfl⟩
  · rintro ⟨q, a⟩ h
    rw [boundary_torus_prod_unitInterval] at h
    rw [Manifold3.ThickenedTorusEnds.connectedComponentIn_boundary_thickenedTorus q h]
    exact Manifold3.not_nonempty_torus_homeomorph_sphere
      (Manifold3.ThickenedTorusEnds.endHomeomorph a)
  · rw [boundary_torus_prod_unitInterval]
    exact Manifold3.CharacteristicPairExamples.isPi1Injective_ends _

/-- Example.  The exterior of the trefoil is a stage: its boundary torus is incompressible. -/
theorem isStage_exterior_trefoil (h : Int.gcd 2 3 = 1) (k : ℤ) :
    IsStage ↥(Knot.TorusKnotTube.tube 2 3 h k).exterior := by
  let T := Knot.TorusKnotTube.tube 2 3 h k
  have : PathConnectedSpace ↥(Knot.torusKnot 2 3 h).complement :=
    Knot.Link.pathConnectedSpace_complement_knot _
  have := T.pathConnectedSpace_exterior
  have hpc : PathConnectedSpace ↥(boundary 3 ↥T.exterior) :=
    T.boundaryTorusHomeomorph.surjective.pathConnectedSpace T.boundaryTorusHomeomorph.continuous
  refine ⟨isCompact_iff_compactSpace.1 T.isCompact_exterior, inferInstance,
    T.isTopologicalManifold_exterior, Manifold3.isIrreducible_knot_exterior T,
    ⟨_, (T.boundaryTorusHomeomorph 1).2⟩, fun x hx => ?_,
    Knot.TorusKnotTube.isPi1Injective_boundary_exterior_two_three h k⟩
  rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hx]
  exact Manifold3.not_nonempty_torus_homeomorph_sphere T.boundaryTorusHomeomorph.symm

/-- Non-example.  The solid torus is not a stage: its boundary is compressible. -/
theorem not_isStage_solidTorus : ¬ IsStage (closedBall (0 : ℂ) 1 × Circle) :=
  fun h => not_isPi1Injective_boundary_solidTorus h.2.2.2.2.2.2

/-- Non-example.  The closed ball is not a stage: its boundary is a sphere. -/
theorem not_isStage_closedBall : ¬ IsStage (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  obtain ⟨x, hx⟩ := h.2.2.2.2.1
  have := simplyConnectedSpace_boundary_closedBall
  refine h.2.2.2.2.2.1 x hx ?_
  rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hx]
  exact ⟨boundaryClosedBallHomeomorph⟩

/-- Non-example.  The 3-torus is not a stage: it has no boundary. -/
theorem not_isStage_torus : ¬ IsStage ((Circle × Circle) × Circle) := fun h =>
  h.2.2.2.2.1.ne_empty boundary_torus_prod_circle

/-- Non-example.  A disconnected manifold, such as the union of two thickened tori, is not a
stage. -/
theorem not_isStage_sum {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [Nonempty M]
    [Nonempty N] : ¬ IsStage (M ⊕ N) := fun h => by
  have := h.2.1
  have h0 : range (Sum.inl : M → M ⊕ N) = univ :=
    isClopen_range_inl.eq_univ (range_nonempty _)
  obtain ⟨x, hx⟩ := h0.ge (mem_univ (Sum.inr (Classical.arbitrary N)))
  exact Sum.inl_ne_inr hx

/-- Property.  A loop of the boundary of a stage that bounds a singular disc in the stage bounds a
singular disc in the boundary. -/
theorem exists_disc_in_boundary {M : Type*} [TopologicalSpace M] (h : IsStage M)
    (d : closedBall (0 : ℂ) 1 → M) (hd : Continuous d)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ boundary 3 M) :
    ∃ g : closedBall (0 : ℂ) 1 → M, Continuous g ∧ range g ⊆ boundary 3 M ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z :=
  h.2.2.2.2.2.2.exists_extension d hd hb

/-- Property.  A space homeomorphic to a stage is a stage. -/
theorem isStage_of_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (h : IsStage M) (e : M ≃ₜ N) : IsStage N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, h3.of_homeomorph e,
    h4.of_homeomorph e, ?_, fun y hy => ?_, ?_⟩
  · rw [← image_boundary e]
    exact h5.image e
  · rw [← image_boundary e] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    rintro ⟨f⟩
    refine h6 x hx ⟨(e.image _).trans ((Homeomorph.setCongr ?_).trans f)⟩
    exact e.image_connectedComponentIn hx
  · rw [← image_boundary e]
    exact h7.image e

/-- Link.  If the boundary of a stage is a torus, it is an incompressible surface of the library. -/
theorem isIncompressible_boundary {M : Type*} [TopologicalSpace M] (h : IsStage M)
    (e : boundary 3 M ≃ₜ Circle × Circle) : Manifold3.IsIncompressible (boundary 3 M) :=
  h.2.2.2.2.2.2.isLoopContractible.isIncompressible_of_torus h.2.2.1 ⟨e⟩

end Published2.HakenStage.Sanity
