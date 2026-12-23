/-
Tests for the number of boundary components of a surface.
-/
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.SolidTorusPieces
import Canon.Lemmas.Surface.BoundaryModels
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Surface.Basic.Witnesses.Invariants
import Canon.Surface.BoundaryComponents

/-!
# Tests for `Surface.numBoundaryComponents`

Values on model surfaces: the closed disc has one boundary circle, the annulus `S¹ × [0, 1]` two,
the torus none, the plane none, the closed half-plane one (its edge).

General facts: the count is carried along by homeomorphisms; it is `0` when the boundary is
empty, `1` when it is connected, and the number of pieces when the boundary is a finite union of
disjoint closed connected pieces.  A surface of genus `g` with `n` boundary circles in the sense
of `Surface.IsOfType` has `n` boundary components.

Surfaces in 3-manifolds: the boundary of a properly embedded surface `S` of `M` is the part of
`S` in the boundary of `M`, so `|∂S|` is the number of connected components of `S ∩ ∂M`.  In the
solid torus `D² × S¹`, the exterior of the unknot, a meridian disc, which is the spanning disc of
the unknot, has one boundary circle; the annulus over a diameter of the disc has two, and the
Möbius band has one.
-/

namespace Surface.BoundaryComponentsSanity

open Set Function TopManifold

open scoped Manifold

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- A surface without boundary has no boundary components. -/
theorem numBoundaryComponents_eq_zero_of_boundary_eq_empty (h : boundary 2 S = ∅) :
    numBoundaryComponents S = 0 := by
  unfold numBoundaryComponents
  rw [h]
  have : IsEmpty (ConnectedComponents ↥(∅ : Set S)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.2 inferInstance
  exact Nat.card_of_isEmpty

/-- A surface with connected boundary has one boundary component. -/
theorem numBoundaryComponents_eq_one_of_isConnected (h : IsConnected (boundary 2 S)) :
    numBoundaryComponents S = 1 := by
  have h1 : ConnectedSpace ↥(boundary 2 S) := Subtype.connectedSpace h
  have h2 : Nonempty (ConnectedComponents ↥(boundary 2 S)) := inferInstance
  have h3 : Subsingleton (ConnectedComponents ↥(boundary 2 S)) := inferInstance
  exact Nat.card_unique

/-- If the boundary of the surface is the union of finitely many pairwise disjoint closed
connected pieces, the number of boundary components is the number of pieces. -/
theorem numBoundaryComponents_eq_card_of_pieces {ι : Type*} [Finite ι] {C : ι → Set S}
    (hC : ∀ i, IsConnected (C i)) (hcl : ∀ i, IsClosed (C i)) (hd : Pairwise (Disjoint on C))
    (h : boundary 2 S = ⋃ i, C i) : numBoundaryComponents S = Nat.card ι := by
  unfold numBoundaryComponents
  rw [h]
  exact FinitePieces.card_connectedComponents hC hcl hd

/-- Homeomorphic surfaces have the same number of boundary components. -/
theorem numBoundaryComponents_congr (e : S ≃ₜ S') :
    numBoundaryComponents S = numBoundaryComponents S' := by
  have h : e '' boundary 2 S = boundary 2 S' := image_boundary e
  unfold numBoundaryComponents
  rw [← h]
  exact FinitePieces.card_connectedComponents_congr (e.image (boundary 2 S))

/-- The closed disc has one boundary circle. -/
theorem numBoundaryComponents_disc : numBoundaryComponents (Metric.closedBall (0 : ℂ) 1) = 1 :=
  numBoundaryComponents_eq_one_of_isConnected isConnected_boundary_complexClosedBall

/-- The annulus `S¹ × [0, 1]` has two boundary circles. -/
theorem numBoundaryComponents_annulus : numBoundaryComponents (Circle × unitInterval) = 2 :=
  card_connectedComponents_boundary_annulus

/-- The torus, a closed surface, has no boundary components. -/
theorem numBoundaryComponents_torus : numBoundaryComponents (Circle × Circle) = 0 :=
  numBoundaryComponents_eq_zero_of_boundary_eq_empty boundary_torus

/-- The plane has no boundary components. -/
theorem numBoundaryComponents_plane : numBoundaryComponents (EuclideanSpace ℝ (Fin 2)) = 0 :=
  numBoundaryComponents_eq_zero_of_boundary_eq_empty boundary_euclideanSpace

/-- The closed half-plane has one boundary component, its edge. -/
theorem numBoundaryComponents_halfPlane : numBoundaryComponents (EuclideanHalfSpace 2) = 1 :=
  numBoundaryComponents_eq_one_of_isConnected isConnected_boundary_halfPlane

/-- A surface of genus `g` with `n` boundary circles and `p` punctures, with charts in the closed
half-plane, has `n` boundary components. -/
theorem numBoundaryComponents_of_isOfType [ChartedSpace (EuclideanHalfSpace 2) S] {g n p : ℕ}
    (h : IsOfType S g n p) : numBoundaryComponents S = n := by
  unfold numBoundaryComponents
  rw [boundary_eq_modelBoundary]
  exact h.card_connectedComponents_boundary (𝓡∂ 2) (by simp)

variable {M : Type*} [TopologicalSpace M]

/-- The boundary of a properly embedded surface of a 3-manifold is the part of the surface in the
boundary of the 3-manifold. -/
theorem image_boundary_of_isProperSubmanifold {F : Set M} (h : IsProperSubmanifold 3 2 F) :
    Subtype.val '' boundary 2 ↥F = F ∩ boundary 3 M := by
  rw [h.boundary_subtype, Subtype.image_preimage_coe]

/-- The number of boundary components of a properly embedded surface `F` of a 3-manifold `M` is
the number of connected components of `F ∩ ∂M`. -/
theorem numBoundaryComponents_of_isProperSubmanifold {F : Set M} (h : IsProperSubmanifold 3 2 F) :
    numBoundaryComponents ↥F = Nat.card (ConnectedComponents ↥(F ∩ boundary 3 M)) := by
  unfold numBoundaryComponents
  rw [h.boundary_subtype]
  exact FinitePieces.card_connectedComponents_congr (preimageValHomeomorph F (boundary 3 M))

/-- A meridian disc of the solid torus `D² × S¹`, the spanning disc of the unknot in its
exterior, has one boundary circle. -/
theorem numBoundaryComponents_meridianDisc :
    numBoundaryComponents ↥{p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1} = 1 := by
  rw [numBoundaryComponents_of_isProperSubmanifold (Manifold3.isProperSubmanifold_meridianDisc 1),
    boundary_solidTorus]
  have h1 : ConnectedSpace ↥({p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1} ∩
      {p | ‖(p.1 : ℂ)‖ = 1}) := Subtype.connectedSpace (SolidTorusPieces.isConnected_meridian 1)
  exact Nat.card_unique

/-- The annulus `{re z = 0}` of the solid torus `D² × S¹`, the product of a diameter of the disc
with the circle, has two boundary circles. -/
theorem numBoundaryComponents_diameterAnnulus :
    numBoundaryComponents ↥{p : Metric.closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ).re = 0} = 2 := by
  have hp : IsProperSubmanifold 3 2
      {p : Metric.closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ).re = 0} :=
    Manifold3.BoundaryArcs.isProperSubmanifold_diameterAnnulus
  rw [numBoundaryComponents_of_isProperSubmanifold hp, boundary_solidTorus]
  exact SolidTorusPieces.card_connectedComponents_annulus_inter_torus

/-- The Möbius band `{(r u, u²)}` of the solid torus `D² × S¹` has one boundary circle. -/
theorem numBoundaryComponents_moebiusBand :
    numBoundaryComponents ↥{p : Metric.closedBall (0 : ℂ) 1 × Circle |
      ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2} = 1 := by
  have hp : IsProperSubmanifold 3 2 {p : Metric.closedBall (0 : ℂ) 1 × Circle |
      ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2} := by
    rw [← Manifold3.moebiusBandIn_eq]
    exact Manifold3.isProperSubmanifold_moebiusBandIn_closedBall
  rw [numBoundaryComponents_of_isProperSubmanifold hp, boundary_solidTorus]
  have h1 : ConnectedSpace ↥({p : Metric.closedBall (0 : ℂ) 1 × Circle |
      ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2} ∩ {p | ‖(p.1 : ℂ)‖ = 1}) :=
    Subtype.connectedSpace SolidTorusPieces.isConnected_moebius_inter_torus
  exact Nat.card_unique

end Surface.BoundaryComponentsSanity
