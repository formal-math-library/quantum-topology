/-
Tests for connected marked surfaces.
-/
import Canon.Skein.ConnectedMarkedSurface
import Canon.Skein.MarkedSurface.Sanity

/-!
# Tests for connected marked surfaces

* Link with `Skein.MarkedSurface`: a connected marked surface is a marked surface on a connected
  surface, and nothing more; on a connected surface the two notions have the same structures.
* Nothing else is asked: `(F, B)` is a connected marked surface exactly when `F` is connected and
  orientable and `B` is a finite subset of the boundary.  There are then exactly two structures,
  one for each orientation; the surface is not empty; a surface without boundary has no marked
  points; marked points may be forgotten.
* Examples: the closed disc with one marked point `(1, 0)`, and with two marked points
  `(3/5, ∓4/5)`; the closed disc with any finite set of points of the unit circle; the closed
  half-plane, which is connected and not compact, with two marked points.
* Non-examples: two disjoint half-planes, and two disjoint discs, are marked surfaces that are
  not connected; a point off the boundary cannot be marked; infinitely many points cannot be
  marked.
-/

namespace Skein.ConnectedMarkedSurfaceSanity

open Set Module
open scoped Manifold ContDiff

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- **Link with marked surfaces.**  The pair `(F, B)` is a connected marked surface exactly when
`F` is connected and `(F, B)` is a marked surface. -/
theorem nonempty_iff_connectedSpace_and_markedSurface :
    Nonempty (ConnectedMarkedSurface F B) ↔ ConnectedSpace F ∧ Nonempty (MarkedSurface F B) :=
  ⟨fun ⟨S⟩ => ⟨S.connected, ⟨S.toMarkedSurface⟩⟩, fun ⟨h, ⟨S⟩⟩ => ⟨⟨S, h⟩⟩⟩

/-- **Link with marked surfaces.**  On a connected surface, forgetting the connectedness is a
bijection from the structures of connected marked surface to the structures of marked surface. -/
theorem bijective_toMarkedSurface [ConnectedSpace F] :
    Function.Bijective
      (ConnectedMarkedSurface.toMarkedSurface :
        ConnectedMarkedSurface F B → MarkedSurface F B) := by
  refine ⟨fun S S' h => ?_, fun S => ⟨⟨S, inferInstance⟩, rfl⟩⟩
  cases S
  cases S'
  simp only [ConnectedMarkedSurface.mk.injEq]
  exact h

/-- **Nothing else is asked.**  The pair `(F, B)` is a connected marked surface exactly when the
surface `F` is connected and orientable and `B` is a finite set contained in the boundary of
`F`. -/
theorem nonempty_iff :
    Nonempty (ConnectedMarkedSurface F B) ↔
      ConnectedSpace F ∧ Manifold.IsOrientableB (𝓡∂ 2) F ∧ B.Finite ∧
        B ⊆ (𝓡∂ 2).boundary F := by
  rw [nonempty_iff_connectedSpace_and_markedSurface, MarkedSurfaceSanity.nonempty_iff]

/-- The surface of a connected marked surface is not empty. -/
theorem nonempty_surface (S : ConnectedMarkedSurface F B) : Nonempty F :=
  S.connected.toNonempty

/-- A connected marked surface is determined by its orientation. -/
theorem eq_of_orientation_eq {S S' : ConnectedMarkedSurface F B}
    (h : S.orientation = S'.orientation) : S = S' := by
  cases S
  cases S'
  simp only [ConnectedMarkedSurface.mk.injEq]
  exact MarkedSurfaceSanity.eq_of_orientation_eq h

/-- A pair `(F, B)` that is a connected marked surface carries exactly two such structures, one
for each of the two orientations of `F`. -/
theorem natCard_eq_two (S : ConnectedMarkedSurface F B) :
    Nat.card (ConnectedMarkedSurface F B) = 2 := by
  have := S.connected
  rw [Nat.card_congr (Equiv.ofBijective _ (bijective_toMarkedSurface (F := F) (B := B)))]
  exact MarkedSurfaceSanity.natCard_eq_two S.toMarkedSurface

/-- The marked points are finitely many points of the boundary: they avoid the interior of the
surface. -/
theorem finite_and_disjoint_interior (S : ConnectedMarkedSurface F B) :
    B.Finite ∧ Disjoint B ((𝓡∂ 2).interior F) :=
  ⟨S.finite, MarkedSurfaceSanity.disjoint_interior S.toMarkedSurface⟩

/-- A connected surface without boundary has no marked points. -/
theorem eq_empty_of_boundaryless [BoundarylessManifold (𝓡∂ 2) F]
    (S : ConnectedMarkedSurface F B) : B = ∅ :=
  MarkedSurfaceSanity.eq_empty_of_boundaryless S.toMarkedSurface

/-- Forgetting some of the marked points gives a connected marked surface. -/
theorem nonempty_subset (S : ConnectedMarkedSurface F B) {B' : Set F} (h : B' ⊆ B) :
    Nonempty (ConnectedMarkedSurface F B') :=
  ⟨⟨⟨S.orientation, S.finite.subset h, h.trans S.subset_boundary⟩, S.connected⟩⟩

/-- Infinitely many points cannot be marked. -/
theorem isEmpty_of_infinite (h : B.Infinite) : IsEmpty (ConnectedMarkedSurface F B) :=
  ⟨fun S => h S.finite⟩

end General

section Disc

/-- **Example.**  The closed unit disc with a set `B` of marked points is a connected marked
surface exactly when `B` is a finite subset of the unit circle. -/
theorem nonempty_disc_iff (B : Set (Manifold.ClosedBall 2)) :
    Nonempty (ConnectedMarkedSurface (Manifold.ClosedBall 2) B) ↔
      B.Finite ∧ ∀ x ∈ B, ‖x.val‖ = 1 := by
  rw [nonempty_iff_connectedSpace_and_markedSurface, MarkedSurfaceSanity.nonempty_disc_iff]
  exact and_iff_right inferInstance

/-- The point `(1, 0)` has norm `1`. -/
theorem norm_one_zero : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- The points `(3/5, ± 4/5)` have norm `1`. -/
theorem norm_three_fifths (s : ℝ) (hs : s = 4 / 5 ∨ s = -(4 / 5)) :
    ‖(!₂[3 / 5, s] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
  rcases hs with rfl | rfl <;> norm_num

/-- **Example.**  The closed disc with the one marked point `(1, 0)` of its boundary circle is a
connected marked surface. -/
theorem nonempty_disc_one_zero :
    Nonempty (ConnectedMarkedSurface (Manifold.ClosedBall 2)
      {Manifold.ClosedBall.mk !₂[1, 0] norm_one_zero.le}) :=
  (nonempty_disc_iff _).2 ⟨Set.finite_singleton _, fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact norm_one_zero⟩

/-- **Example.**  The closed disc with the two marked points `(3/5, -4/5)` and `(3/5, 4/5)` of
its boundary circle is a connected marked surface. -/
theorem nonempty_disc_pair :
    Nonempty (ConnectedMarkedSurface (Manifold.ClosedBall 2)
      {Manifold.ClosedBall.mk !₂[3 / 5, -(4 / 5)] (norm_three_fifths _ (Or.inr rfl)).le,
        Manifold.ClosedBall.mk !₂[3 / 5, 4 / 5] (norm_three_fifths _ (Or.inl rfl)).le}) := by
  refine (nonempty_disc_iff _).2 ⟨Set.toFinite _, fun x hx => ?_⟩
  rcases hx with rfl | rfl
  · exact norm_three_fifths _ (Or.inr rfl)
  · exact norm_three_fifths _ (Or.inl rfl)

/-- **Non-example.**  The centre of the closed disc cannot be marked: it is not on the
boundary. -/
theorem isEmpty_disc_centre :
    IsEmpty (ConnectedMarkedSurface (Manifold.ClosedBall 2)
      {Manifold.ClosedBall.mk 0 (by simp)}) := by
  refine ⟨fun S => ?_⟩
  have h := ((nonempty_disc_iff _).1 ⟨S⟩).2 _ rfl
  have h0 : ‖(Manifold.ClosedBall.mk (0 : EuclideanSpace ℝ (Fin 2)) (by simp)).val‖ = 0 :=
    norm_zero
  rw [h0] at h
  exact zero_ne_one h

/-- **Non-example.**  Two disjoint copies of the closed disc form a marked surface, but not a
connected one. -/
theorem isEmpty_sum_disc :
    Nonempty (MarkedSurface (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) ∅) ∧
      IsEmpty (ConnectedMarkedSurface (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) ∅) :=
  ⟨MarkedSurfaceSanity.nonempty_sum_disc.1,
    ⟨fun S => MarkedSurfaceSanity.nonempty_sum_disc.2.2 S.connected⟩⟩

end Disc

section HalfPlane

attribute [local instance] MarkedSurfaceSanity.t2Space_halfPlane
  MarkedSurfaceSanity.secondCountableTopology_halfPlane

/-- **Example.**  The closed half-plane, which is connected and not compact, with two marked
points on its boundary line, the points `(0, 0)` and `(0, 1)`, is a connected marked surface. -/
theorem nonempty_halfPlane_pair :
    Nonempty (ConnectedMarkedSurface (EuclideanHalfSpace 2)
      {(⟨!₂[0, 0], le_refl _⟩ : EuclideanHalfSpace 2), ⟨!₂[0, 1], le_refl _⟩}) :=
  nonempty_iff_connectedSpace_and_markedSurface.2
    ⟨inferInstance, MarkedSurfaceSanity.nonempty_halfPlane_pair⟩

/-- **Non-example.**  The point `(1, 0)` of the closed half-plane, which is off the boundary
line, cannot be marked. -/
theorem isEmpty_halfPlane_interior :
    IsEmpty (ConnectedMarkedSurface (EuclideanHalfSpace 2)
      {(⟨!₂[1, 0], zero_le_one⟩ : EuclideanHalfSpace 2)}) :=
  ⟨fun S => (MarkedSurfaceSanity.isEmpty_halfPlane_interior ⟨!₂[1, 0], zero_le_one⟩
    zero_lt_one).false S.toMarkedSurface⟩

/-- **Non-example.**  Two disjoint copies of the closed half-plane, without marked points, do not
form a connected marked surface, though they form a marked surface. -/
theorem isEmpty_sum_halfPlane :
    IsEmpty (ConnectedMarkedSurface (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ∅) := by
  refine ⟨fun S => ?_⟩
  have := S.connected
  have h1 : Set.range (Sum.inl : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 ⊕
      EuclideanHalfSpace 2) = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨Sum.inl default, default, rfl⟩
  have h2 : (Sum.inr default : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ∈
      Set.range (Sum.inl : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 ⊕
        EuclideanHalfSpace 2) := by
    rw [h1]
    exact Set.mem_univ _
  obtain ⟨y, hy⟩ := h2
  exact Sum.inl_ne_inr hy

/-- **Non-example.**  The closed half-plane with its whole boundary line marked is not a
connected marked surface: there are infinitely many marked points. -/
theorem isEmpty_halfPlane_boundary :
    IsEmpty (ConnectedMarkedSurface (EuclideanHalfSpace 2)
      ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))) :=
  isEmpty_of_infinite MarkedSurfaceSanity.infinite_boundary_halfPlane

end HalfPlane

end Skein.ConnectedMarkedSurfaceSanity
