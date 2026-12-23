/-
Tests for compact connected oriented 3-manifolds with empty or toroidal boundary.
-/
import Canon.Topology.ThreeManifold.ToroidalBoundary
import Canon.Lemmas.Manifold3.ExcludedSurfaces
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold.Models.SphereInclusion
import Canon.Manifold.Orientation.Sum
import Canon.Manifold3.BoundaryTorus
import Canon.Manifold3.Models.CircleProduct
import Canon.Manifold3.Models.SolidTorusBoundary
import Canon.Manifold3.Models.Standard

/-!
# Tests for `IsToroidalThreeManifold`

* The conditions do not involve the orientation, they are invariant under homeomorphisms, and
  for a closed manifold they reduce to compactness and connectedness.
* The boundary components are the boundary tori of `Manifold3.IsBoundaryTorus`.
* Examples: the 3-torus, the 3-sphere and `S¹ × S²`, which are closed, and the solid torus,
  whose boundary is one torus, with both of its orientations.
* Non-examples: the closed 3-ball, whose boundary is a sphere; `ℝ³`, which is not compact; two
  disjoint 3-tori; the empty manifold.
-/

namespace ToroidalBoundarySanity

open Set Topology Metric Manifold Manifold3
open scoped Manifold ContDiff

section General

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N]
  [SecondCountableTopology N] [IsManifold (𝓡∂ 3) 1 N]

/-! ### The orientation is a datum on which the conditions do not depend -/

/-- The conditions hold for one orientation of `N` exactly when they hold for another. -/
theorem isToroidalThreeManifold_congr (o o' : Orientation (𝓡∂ 3) N) :
    IsToroidalThreeManifold N o ↔ IsToroidalThreeManifold N o' :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- Reversing the orientation changes nothing. -/
theorem isToroidalThreeManifold_neg_iff (o : Orientation (𝓡∂ 3) N) :
    IsToroidalThreeManifold N (-o) ↔ IsToroidalThreeManifold N o :=
  isToroidalThreeManifold_congr _ _

/-! ### The boundary -/

/-- A compact connected oriented 3-manifold without boundary points qualifies: the boundary
may be empty. -/
theorem isToroidalThreeManifold_of_boundary_eq_empty [CompactSpace N] [ConnectedSpace N]
    (h : (𝓡∂ 3).boundary N = ∅) (o : Orientation (𝓡∂ 3) N) : IsToroidalThreeManifold N o :=
  ⟨inferInstance, inferInstance, fun y hy => absurd hy (by rw [h]; exact notMem_empty y)⟩

/-- For a manifold without boundary points the notion is: compact and connected. -/
theorem isToroidalThreeManifold_iff_of_boundary_eq_empty (h : (𝓡∂ 3).boundary N = ∅)
    (o : Orientation (𝓡∂ 3) N) :
    IsToroidalThreeManifold N o ↔ CompactSpace N ∧ ConnectedSpace N :=
  ⟨fun hN => ⟨hN.1, hN.2⟩, fun ⟨_, _⟩ => isToroidalThreeManifold_of_boundary_eq_empty h o⟩

/-- When the boundary is connected and not empty, the condition on it is that the whole
boundary is a torus. -/
theorem isToroidalThreeManifold_iff_of_isConnected_boundary
    (hb : IsConnected ((𝓡∂ 3).boundary N)) (o : Orientation (𝓡∂ 3) N) :
    IsToroidalThreeManifold N o ↔ CompactSpace N ∧ ConnectedSpace N ∧
      Nonempty ((𝓡∂ 3).boundary N ≃ₜ Circle × Circle) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := hb.nonempty
    have := h.boundary_torus y hy
    rw [hb.isPreconnected.connectedComponentIn hy] at this
    exact ⟨h.1, h.2, this⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun y hy => ?_⟩
    rw [hb.isPreconnected.connectedComponentIn hy]
    exact h3

/-- The components of the boundary are the boundary tori of `Manifold3.IsBoundaryTorus`: the
condition on the boundary is that each of its connected components is one. -/
theorem isToroidalThreeManifold_iff_isBoundaryTorus (o : Orientation (𝓡∂ 3) N) :
    IsToroidalThreeManifold N o ↔ CompactSpace N ∧ ConnectedSpace N ∧
      ∀ T : Set N, (∃ y ∈ (𝓡∂ 3).boundary N,
        T = connectedComponentIn ((𝓡∂ 3).boundary N) y) → IsBoundaryTorus N T := by
  constructor
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    rintro T ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, h.boundary_torus y hy⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun y hy => (h3 _ ⟨y, hy, rfl⟩).2⟩

variable {o : Orientation (𝓡∂ 3) N}

/-- The boundary is compact. -/
theorem isCompact_boundary (h : IsToroidalThreeManifold N o) :
    IsCompact ((𝓡∂ 3).boundary N) :=
  have := h.compactSpace
  ((𝓡∂ 3).isClosed_boundary (M := N) one_ne_zero).isCompact

/-- Each boundary component is compact. -/
theorem isCompact_connectedComponentIn_boundary (h : IsToroidalThreeManifold N o) {y : N}
    (hy : y ∈ (𝓡∂ 3).boundary N) :
    IsCompact (connectedComponentIn ((𝓡∂ 3).boundary N) y) := by
  obtain ⟨e⟩ := h.boundary_torus y hy
  exact isCompact_iff_compactSpace.2 e.symm.compactSpace

/-- No boundary component is a 2-sphere. -/
theorem not_nonempty_homeomorph_sphere (h : IsToroidalThreeManifold N o) {y : N}
    (hy : y ∈ (𝓡∂ 3).boundary N) :
    ¬ Nonempty (connectedComponentIn ((𝓡∂ 3).boundary N) y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  not_nonempty_homeomorph_sphere_of_homeomorph_torus (h.boundary_torus y hy)

/-- No boundary component is a disc. -/
theorem not_nonempty_homeomorph_closedBall (h : IsToroidalThreeManifold N o) {y : N}
    (hy : y ∈ (𝓡∂ 3).boundary N) :
    ¬ Nonempty (connectedComponentIn ((𝓡∂ 3).boundary N) y ≃ₜ closedBall (0 : ℂ) 1) :=
  not_nonempty_homeomorph_closedBall_of_homeomorph_torus (h.boundary_torus y hy)

/-- The manifold is not empty. -/
theorem nonempty (h : IsToroidalThreeManifold N o) : Nonempty N :=
  h.connectedSpace.toNonempty

/-! ### Invariance -/

/-- The notion is a homeomorphism invariant of oriented 3-manifolds: a homeomorphism carries
boundary components to boundary components. -/
theorem isToroidalThreeManifold_of_homeomorph {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanHalfSpace 3) N'] [T2Space N'] [SecondCountableTopology N']
    [IsManifold (𝓡∂ 3) 1 N'] (e : N ≃ₜ N') (o' : Orientation (𝓡∂ 3) N')
    (h : IsToroidalThreeManifold N o) : IsToroidalThreeManifold N' o' := by
  have := h.compactSpace
  have := h.connectedSpace
  have hb : e '' (𝓡∂ 3).boundary N = (𝓡∂ 3).boundary N' := by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.image_boundary e
  refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, fun y' hy' => ?_⟩
  rw [← hb] at hy'
  obtain ⟨y, hy, rfl⟩ := hy'
  obtain ⟨g⟩ := h.boundary_torus y hy
  rw [← hb, ← e.image_connectedComponentIn hy]
  exact ⟨(e.image _).symm.trans g⟩

end General

/-! ### Examples -/

/-- The 3-torus with its standard orientation: a closed example. -/
theorem isToroidalThreeManifold_threeTorus :
    IsToroidalThreeManifold ThreeTorus ThreeTorus.orientation :=
  isToroidalThreeManifold_of_boundary_eq_empty ThreeTorus.boundary_eq_empty _

/-- The 3-sphere with its standard orientation. -/
theorem isToroidalThreeManifold_threeSphere :
    IsToroidalThreeManifold ThreeSphere ThreeSphere.orientation :=
  haveI := ThreeSphere.connectedSpace
  isToroidalThreeManifold_of_boundary_eq_empty ThreeSphere.boundary_eq_empty _

/-- `S¹ × S²` with its standard orientation. -/
theorem isToroidalThreeManifold_circleSphere :
    IsToroidalThreeManifold CircleSphere CircleSphere.orientation :=
  haveI := CircleSphere.connectedSpace
  isToroidalThreeManifold_of_boundary_eq_empty CircleSphere.boundary_eq_empty _

/-- The solid torus `S¹ × D²` with its standard orientation: its boundary is one torus. -/
theorem isToroidalThreeManifold_solidTorus :
    IsToroidalThreeManifold SolidTorus SolidTorus.orientation :=
  (isToroidalThreeManifold_iff_of_isConnected_boundary SolidTorus.isConnected_boundary _).2
    ⟨inferInstance, inferInstance, SolidTorus.nonempty_homeomorph_boundary⟩

/-- The solid torus with the reversed orientation. -/
theorem isToroidalThreeManifold_solidTorus_neg :
    IsToroidalThreeManifold SolidTorus (-SolidTorus.orientation) :=
  (isToroidalThreeManifold_neg_iff _).2 isToroidalThreeManifold_solidTorus

/-- There is an example without boundary points. -/
theorem exists_isToroidalThreeManifold_boundary_eq_empty :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (_ : SecondCountableTopology N) (_ : IsManifold (𝓡∂ 3) 1 N)
      (o : Orientation (𝓡∂ 3) N), IsToroidalThreeManifold N o ∧ (𝓡∂ 3).boundary N = ∅ :=
  ⟨ThreeTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ThreeTorus.orientation, isToroidalThreeManifold_threeTorus, ThreeTorus.boundary_eq_empty⟩

/-- There is an example whose boundary is connected and is a torus. -/
theorem exists_isToroidalThreeManifold_boundary_torus :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (_ : SecondCountableTopology N) (_ : IsManifold (𝓡∂ 3) 1 N)
      (o : Orientation (𝓡∂ 3) N), IsToroidalThreeManifold N o ∧
        IsConnected ((𝓡∂ 3).boundary N) ∧ Nonempty ((𝓡∂ 3).boundary N ≃ₜ Circle × Circle) :=
  ⟨SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    SolidTorus.orientation, isToroidalThreeManifold_solidTorus, SolidTorus.isConnected_boundary,
    SolidTorus.nonempty_homeomorph_boundary⟩

/-- The thickened torus `T² × [0, 1]` with its standard orientation: its boundary consists of
two tori, those at the levels `0` and `1`. -/
theorem isToroidalThreeManifold_thickTorus :
    IsToroidalThreeManifold TorusIcc TorusIcc.orientation :=
  ⟨inferInstance, inferInstance, fun _ hy =>
    TorusIcc.nonempty_homeomorph_connectedComponentIn_boundary hy⟩

/-- There is an example whose boundary is not connected: the boundary may consist of several
tori. -/
theorem exists_isToroidalThreeManifold_not_isPreconnected_boundary :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (_ : SecondCountableTopology N) (_ : IsManifold (𝓡∂ 3) 1 N)
      (o : Orientation (𝓡∂ 3) N), IsToroidalThreeManifold N o ∧
        ¬ IsPreconnected ((𝓡∂ 3).boundary N) :=
  ⟨TorusIcc, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    TorusIcc.orientation, isToroidalThreeManifold_thickTorus,
    TorusIcc.not_isPreconnected_boundary⟩

/-! ### Non-examples -/

/-- The boundary of the closed 3-ball is a 2-sphere. -/
theorem nonempty_homeomorph_boundary_closedBall :
    Nonempty ((𝓡∂ 3).boundary (ClosedBall 3) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨(Homeomorph.setCongr (ClosedBall.range_sphereInclusion 2).symm).trans
    (ClosedBall.isEmbedding_sphereInclusion 2).toHomeomorph.symm⟩

/-- The boundary of the closed 3-ball is connected. -/
theorem isConnected_boundary_closedBall : IsConnected ((𝓡∂ 3).boundary (ClosedBall 3)) := by
  have := CircleSphere.connectedSpace_sphere
  rw [← ClosedBall.range_sphereInclusion 2]
  exact isConnected_range (ClosedBall.isEmbedding_sphereInclusion 2).continuous

/-- The closed 3-ball is compact, connected and orientable, but with no orientation is it a
manifold with empty or toroidal boundary: its boundary is a 2-sphere. -/
theorem not_isToroidalThreeManifold_closedBall (o : Orientation (𝓡∂ 3) (ClosedBall 3)) :
    ¬ IsToroidalThreeManifold (ClosedBall 3) o := fun h =>
  not_nonempty_homeomorph_sphere_of_homeomorph_torus
    ((isToroidalThreeManifold_iff_of_isConnected_boundary isConnected_boundary_closedBall o).1
      h).2.2 nonempty_homeomorph_boundary_closedBall

/-- `ℝ³` is connected, orientable and without boundary, but it is not compact. -/
theorem not_isToroidalThreeManifold_euclideanThreeSpace
    (o : Orientation (𝓡∂ 3) EuclideanThreeSpace) :
    ¬ IsToroidalThreeManifold EuclideanThreeSpace o := fun h =>
  EuclideanThreeSpace.not_compactSpace h.compactSpace

/-- Two disjoint 3-tori form a compact orientable 3-manifold without boundary that is not
connected. -/
theorem not_isToroidalThreeManifold_sum (o : Orientation (𝓡∂ 3) (ThreeTorus ⊕ ThreeTorus)) :
    ¬ IsToroidalThreeManifold (ThreeTorus ⊕ ThreeTorus) o := by
  intro h
  have := h.connectedSpace
  have hu : range (Sum.inl : ThreeTorus → ThreeTorus ⊕ ThreeTorus) = univ :=
    IsClopen.eq_univ ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨_, mem_range_self (ThreeTorus.mk 1 1 1)⟩
  have hmem : (Sum.inr (ThreeTorus.mk 1 1 1) : ThreeTorus ⊕ ThreeTorus) ∈
      range (Sum.inl : ThreeTorus → ThreeTorus ⊕ ThreeTorus) := hu ▸ mem_univ _
  obtain ⟨x, hx⟩ := hmem
  exact Sum.inl_ne_inr hx

/-- Compactness is needed: some connected oriented 3-manifold without boundary points fails. -/
theorem exists_not_isToroidalThreeManifold_of_connectedSpace :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (_ : SecondCountableTopology N) (_ : IsManifold (𝓡∂ 3) 1 N)
      (o : Orientation (𝓡∂ 3) N), ConnectedSpace N ∧ (𝓡∂ 3).boundary N = ∅ ∧
        ¬ IsToroidalThreeManifold N o :=
  ⟨EuclideanThreeSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    EuclideanThreeSpace.orientation, inferInstance,
    ModelWithCorners.Boundaryless.boundary_eq_empty,
    not_isToroidalThreeManifold_euclideanThreeSpace _⟩

/-- Connectedness is needed: some compact oriented 3-manifold without boundary points fails. -/
theorem exists_not_isToroidalThreeManifold_of_compactSpace :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (_ : SecondCountableTopology N) (_ : IsManifold (𝓡∂ 3) 1 N)
      (o : Orientation (𝓡∂ 3) N), CompactSpace N ∧ (𝓡∂ 3).boundary N = ∅ ∧
        ¬ IsToroidalThreeManifold N o :=
  ⟨ThreeTorus ⊕ ThreeTorus, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ThreeTorus.orientation.sum ThreeTorus.orientation, inferInstance,
    ModelWithCorners.Boundaryless.boundary_eq_empty, not_isToroidalThreeManifold_sum _⟩

/-- The condition on the boundary is needed: some compact connected oriented 3-manifold
fails. -/
theorem exists_not_isToroidalThreeManifold_of_compactSpace_of_connectedSpace :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (_ : SecondCountableTopology N) (_ : IsManifold (𝓡∂ 3) 1 N)
      (o : Orientation (𝓡∂ 3) N), CompactSpace N ∧ ConnectedSpace N ∧
        ¬ IsToroidalThreeManifold N o :=
  ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 3, inferInstance, inferInstance,
    not_isToroidalThreeManifold_closedBall _⟩

/-- An empty manifold is not one: a connected space has a point. -/
theorem not_isToroidalThreeManifold_of_isEmpty {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N] [SecondCountableTopology N]
    [IsManifold (𝓡∂ 3) 1 N] [IsEmpty N] (o : Orientation (𝓡∂ 3) N) :
    ¬ IsToroidalThreeManifold N o := fun h =>
  not_isEmpty_iff.2 h.connectedSpace.toNonempty inferInstance

end ToroidalBoundarySanity
