/-
Tests for generalized marked surfaces.
-/
import Canon.Skein.GeneralizedMarkedSurface
import Canon.Skein.MarkedSurface.Sanity

/-!
# Tests for generalized marked surfaces

* A generalized marked surface is exactly a pointed surface on a compact connected surface:
  the half-plane and two disjoint discs carry none.
* A pointed surface is an orientation together with a finite set of points, and
  nothing else: a surface carries one with a given set of marked points exactly when it is
  orientable and the set is finite; the orientation is a datum, and on a connected surface
  there are two structures with the same marked points.
* It is marked on the boundary exactly when no marked point is interior; these are the marked
  surfaces of `Skein.MarkedSurface`, with the same orientation.  Without marked points it is
  always one, and on a surface without boundary only then.
* The closed unit disc, compact and connected, with two marked points on the unit circle is a
  marked surface, the bigon; with a marked point inside the circle it is a generalized marked
  surface and not a marked surface.
* The closed half-plane, connected and not compact, with the marked points `(0, 0)`, `(0, 1)` is
  a pointed surface marked on the boundary, and so it is without marked points; with the marked
  point `(1, 0)` it is a pointed surface that is not marked on the boundary.
-/

namespace Skein.GeneralizedMarkedSurfaceSanity

open Set Module MarkedSurfaceSanity
open scoped Manifold ContDiff

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-! ### The structure -/

/-- Two generalized marked surfaces on the same surface are equal as soon as they have the same
orientation and the same marked points. -/
theorem eq_of_orientation_eq_of_marked_eq {S S' : PointedSurface F}
    (ho : S.orientation = S'.orientation) (hm : S.marked = S'.marked) : S = S' := by
  cases S
  cases S'
  simp only [PointedSurface.mk.injEq]
  exact ⟨ho, hm⟩

/-- **Nothing else is asked.**  A surface `F` carries a structure of generalized marked surface
with the set `P` of marked points exactly when `F` is orientable and `P` is finite. -/
theorem exists_marked_eq_iff (P : Set F) :
    (∃ S : PointedSurface F, (S.marked : Set F) = P) ↔
      Manifold.IsOrientableB (𝓡∂ 2) F ∧ P.Finite := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨⟨S.orientation⟩, S.marked.finite_toSet⟩
  · rintro ⟨⟨o⟩, hP⟩
    exact ⟨⟨o, hP.toFinset⟩, hP.coe_toFinset⟩

/-- The marked points form a closed discrete subset of the surface. -/
theorem isClosed_marked (S : PointedSurface F) : IsClosed (S.marked : Set F) :=
  S.marked.finite_toSet.isClosed

/-- The surface with the reversed orientation and the same marked points is a generalized marked
surface, and it is a marked surface when the given one is. -/
theorem exists_orientation_eq_neg (S : PointedSurface F) :
    ∃ S' : PointedSurface F, S'.orientation = -S.orientation ∧
      S'.marked = S.marked ∧ (S'.IsMarkedOnBoundary ↔ S.IsMarkedOnBoundary) :=
  ⟨⟨-S.orientation, S.marked⟩, rfl, rfl, Iff.rfl⟩

/-- **The orientation is a datum**: reversing it changes the generalized marked surface, unless
the surface is empty. -/
theorem ne_of_orientation_eq_neg [Nonempty F] {S S' : PointedSurface F}
    (h : S'.orientation = -S.orientation) : S' ≠ S := by
  rintro rfl
  obtain ⟨x⟩ := ‹Nonempty F›
  have h1 := congrArg (fun o => o.toFun x) h
  simp only [Manifold.Orientation.neg_toFun] at h1
  exact Module.Ray.ne_neg_self _ h1

/-- On a connected surface, as in the source, two generalized marked surfaces with the same
marked points are equal or differ by the reversal of the orientation. -/
theorem orientation_eq_or_eq_neg_of_connected [ConnectedSpace F]
    (S S' : PointedSurface F) :
    S'.orientation = S.orientation ∨ S'.orientation = -S.orientation :=
  Manifold.Orientation.eq_or_eq_neg _ _

/-! ### Marked surfaces -/

/-- A generalized marked surface is a marked surface exactly when no marked point is an interior
point of the surface. -/
theorem isMarkedSurface_iff_disjoint_interior (S : PointedSurface F) :
    S.IsMarkedOnBoundary ↔ Disjoint (S.marked : Set F) ((𝓡∂ 2).interior F) := by
  rw [Set.disjoint_left]
  exact forall₂_congr fun p _ => (𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint p

/-- **Link**: a generalized marked surface whose marked points lie on the boundary gives a
marked surface in the sense of `Skein.MarkedSurface`, with the same orientation and the same
marked points. -/
theorem exists_markedSurface_orientation_eq (S : PointedSurface F)
    (h : S.IsMarkedOnBoundary) :
    ∃ T : MarkedSurface F (S.marked : Set F), T.orientation = S.orientation :=
  ⟨⟨S.orientation, S.marked.finite_toSet, fun p hp => h p hp⟩, rfl⟩

/-- **Link**: the marked surfaces `(F, B)` in the sense of `Skein.MarkedSurface` are the
generalized marked surfaces with set of marked points `B` that are marked surfaces, with the same
orientations. -/
theorem exists_markedSurface_iff (B : Set F) (o : Manifold.Orientation (𝓡∂ 2) F) :
    (∃ T : MarkedSurface F B, T.orientation = o) ↔
      ∃ S : PointedSurface F,
        S.orientation = o ∧ (S.marked : Set F) = B ∧ S.IsMarkedOnBoundary := by
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨⟨T.orientation, T.finite.toFinset⟩, rfl, T.finite.coe_toFinset, fun p hp => ?_⟩
    exact T.subset_boundary (T.finite.mem_toFinset.1 hp)
  · rintro ⟨S, rfl, rfl, h⟩
    exact exists_markedSurface_orientation_eq S h

/-- A generalized marked surface without marked points is a marked surface. -/
theorem isMarkedSurface_of_marked_eq_empty (S : PointedSurface F)
    (h : S.marked = ∅) : S.IsMarkedOnBoundary := by
  intro p hp
  rw [h] at hp
  exact absurd hp (Finset.notMem_empty p)

/-- On a surface without boundary, a generalized marked surface is a marked surface only when it
has no marked points. -/
theorem isMarkedSurface_iff_of_boundaryless [BoundarylessManifold (𝓡∂ 2) F]
    (S : PointedSurface F) : S.IsMarkedOnBoundary ↔ S.marked = ∅ := by
  refine ⟨fun h => Finset.eq_empty_of_forall_notMem fun p hp => ?_,
    isMarkedSurface_of_marked_eq_empty S⟩
  have h1 := h p hp
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
  exact h1

/-! ### Compactness and connectedness -/

/-- **The source's notion.**  A pointed surface is a generalized marked surface exactly when the
surface is compact and connected, and then in one way only. -/
theorem existsUnique_generalized_iff (S : PointedSurface F) :
    (∃! T : GeneralizedMarkedSurface F, T.toPointedSurface = S) ↔
      CompactSpace F ∧ ConnectedSpace F := by
  constructor
  · rintro ⟨T, -, -⟩
    exact ⟨T.compactSpace, T.connectedSpace⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨S, h, h'⟩, rfl, ?_⟩
    rintro T rfl
    rfl

/-- A generalized marked surface is a marked surface exactly when all its marked points lie on
the boundary. -/
theorem isMarkedSurface_iff (T : GeneralizedMarkedSurface F) :
    T.IsMarkedSurface ↔ ∀ p ∈ T.marked, p ∈ (𝓡∂ 2).boundary F :=
  Iff.rfl

/-- Two generalized marked surfaces with the same marked points are equal or differ by the
orientation, which is then reversed. -/
theorem eq_or_orientation_eq_neg (T T' : GeneralizedMarkedSurface F)
    (h : T.marked = T'.marked) : T' = T ∨ T'.orientation = -T.orientation := by
  have := T.connectedSpace
  refine (Manifold.Orientation.eq_or_eq_neg T'.orientation T.orientation).imp_left fun ho => ?_
  obtain ⟨S, hc, hn⟩ := T
  obtain ⟨S', hc', hn'⟩ := T'
  obtain rfl : S' = S := eq_of_orientation_eq_of_marked_eq ho h.symm
  rfl

/-- **Non-example.**  The empty surface, compact and not connected, carries no generalized marked
surface. -/
theorem isEmpty_generalized_empty [IsEmpty F] : IsEmpty (GeneralizedMarkedSurface F) :=
  ⟨fun T => isEmptyElim (T.connectedSpace.toNonempty.some)⟩

end General

/-! ### The closed unit disc: compact and connected, as in the source -/

section Disc

/-- On the closed unit disc, a generalized marked surface is a marked surface exactly when its
marked points lie on the unit circle. -/
theorem isMarkedSurface_disc_iff (S : PointedSurface (Manifold.ClosedBall 2)) :
    S.IsMarkedOnBoundary ↔ ∀ p ∈ S.marked, ‖p.val‖ = 1 :=
  forall₂_congr fun p _ => Manifold.ClosedBall.isBoundaryPoint_iff p

/-- **Example** (the bigon).  The closed unit disc, which is compact and connected, with two
marked points on the unit circle is a marked surface. -/
theorem exists_disc_pair (p q : Manifold.ClosedBall 2) (hp : ‖p.val‖ = 1) (hq : ‖q.val‖ = 1) :
    CompactSpace (Manifold.ClosedBall 2) ∧ ConnectedSpace (Manifold.ClosedBall 2) ∧
      ∃ S : PointedSurface (Manifold.ClosedBall 2),
        (S.marked : Set (Manifold.ClosedBall 2)) = {p, q} ∧ S.IsMarkedOnBoundary := by
  classical
  refine ⟨inferInstance, inferInstance, ⟨Manifold.ClosedBall.orientation 2, {p, q}⟩, ?_, ?_⟩
  · simp
  · rw [isMarkedSurface_disc_iff]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.1 hx]
      exact hq

/-- **Example**.  The closed unit disc with one marked point inside the unit circle is a
generalized marked surface that is not a marked surface: the marked point is a puncture. -/
theorem exists_disc_interior (p : Manifold.ClosedBall 2) (hp : ‖p.val‖ < 1) :
    ∃ S : PointedSurface (Manifold.ClosedBall 2),
      (S.marked : Set (Manifold.ClosedBall 2)) = {p} ∧ ¬ S.IsMarkedOnBoundary := by
  refine ⟨⟨Manifold.ClosedBall.orientation 2, {p}⟩, by simp, fun h => ?_⟩
  rw [isMarkedSurface_disc_iff] at h
  exact hp.ne (h p (Finset.mem_singleton_self p))

/-- **Example**.  Marked points may lie on the boundary and in the interior at the same time:
the closed unit disc with one marked point on the unit circle and one inside it is a generalized
marked surface, and not a marked surface. -/
theorem exists_disc_mixed (p q : Manifold.ClosedBall 2) (hq : ‖q.val‖ < 1) :
    ∃ S : PointedSurface (Manifold.ClosedBall 2),
      (S.marked : Set (Manifold.ClosedBall 2)) = {p, q} ∧ ¬ S.IsMarkedOnBoundary := by
  classical
  refine ⟨⟨Manifold.ClosedBall.orientation 2, {p, q}⟩, by simp, fun h => ?_⟩
  rw [isMarkedSurface_disc_iff] at h
  exact hq.ne (h q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))

/-- **Example** (the bigon).  The closed unit disc with two marked points on the unit circle is
a generalized marked surface, and a marked surface. -/
theorem exists_generalized_disc_pair (p q : Manifold.ClosedBall 2) (hp : ‖p.val‖ = 1)
    (hq : ‖q.val‖ = 1) :
    ∃ T : GeneralizedMarkedSurface (Manifold.ClosedBall 2),
      (T.marked : Set (Manifold.ClosedBall 2)) = {p, q} ∧ T.IsMarkedSurface := by
  obtain ⟨hc, hn, S, hm, hS⟩ := exists_disc_pair p q hp hq
  exact ⟨⟨S, hc, hn⟩, hm, hS⟩

/-- **Example.**  The closed unit disc with a puncture, a marked point inside the unit circle, is
a generalized marked surface and not a marked surface. -/
theorem exists_generalized_disc_interior (p : Manifold.ClosedBall 2) (hp : ‖p.val‖ < 1) :
    ∃ T : GeneralizedMarkedSurface (Manifold.ClosedBall 2),
      (T.marked : Set (Manifold.ClosedBall 2)) = {p} ∧ ¬ T.IsMarkedSurface := by
  obtain ⟨S, hm, hS⟩ := exists_disc_interior p hp
  exact ⟨⟨S, inferInstance, inferInstance⟩, hm, hS⟩

/-- **Non-example.**  Two disjoint closed discs, a compact split surface, carry no generalized
marked surface. -/
theorem isEmpty_generalized_sum_disc :
    IsEmpty (GeneralizedMarkedSurface (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2)) :=
  ⟨fun T => MarkedSurfaceSanity.nonempty_sum_disc.2.2 T.connectedSpace⟩

end Disc

/-! ### The closed half-plane: connected and not compact -/

section HalfPlane

attribute [local instance] t2Space_halfPlane secondCountableTopology_halfPlane

/-- On the closed half-plane, a generalized marked surface is a marked surface exactly when its
marked points lie on the boundary line, where the first coordinate vanishes. -/
theorem isMarkedSurface_halfPlane_iff (S : PointedSurface (EuclideanHalfSpace 2)) :
    S.IsMarkedOnBoundary ↔ ∀ p ∈ S.marked, p.1 0 = 0 :=
  forall₂_congr fun p _ => SurfaceDiagram.isBoundaryPoint_halfSpace_iff p

/-- **Example**.  The closed half-plane with the two marked points `(0, 0)` and `(0, 1)` on its
boundary line is a marked surface. -/
theorem exists_halfPlane_pair :
    ∃ S : PointedSurface (EuclideanHalfSpace 2),
      (S.marked : Set (EuclideanHalfSpace 2)) =
        {(⟨!₂[0, 0], le_refl _⟩ : EuclideanHalfSpace 2), ⟨!₂[0, 1], le_refl _⟩} ∧
      S.IsMarkedOnBoundary := by
  classical
  refine ⟨⟨Manifold.Orientation.ofModel (𝓡∂ 2)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation,
    {(⟨!₂[0, 0], le_refl _⟩ : EuclideanHalfSpace 2), ⟨!₂[0, 1], le_refl _⟩}⟩, by simp, ?_⟩
  rw [isMarkedSurface_halfPlane_iff]
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rfl
  · rw [Finset.mem_singleton.1 hx]
    rfl

/-- **Example**.  The closed half-plane without marked points is a generalized marked surface,
and a marked surface: the set of marked points may be empty. -/
theorem exists_halfPlane_empty :
    ∃ S : PointedSurface (EuclideanHalfSpace 2), S.marked = ∅ ∧ S.IsMarkedOnBoundary :=
  ⟨⟨Manifold.Orientation.ofModel (𝓡∂ 2)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation, ∅⟩, rfl,
    isMarkedSurface_of_marked_eq_empty _ rfl⟩

/-- **Example**.  The closed half-plane with the marked point `(1, 0)`, off the boundary line, is
a generalized marked surface: marked points may lie in the interior. -/
theorem exists_halfPlane_interior :
    ∃ S : PointedSurface (EuclideanHalfSpace 2),
      (S.marked : Set (EuclideanHalfSpace 2)) =
        {(⟨!₂[1, 0], zero_le_one⟩ : EuclideanHalfSpace 2)} :=
  ⟨⟨Manifold.Orientation.ofModel (𝓡∂ 2)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation,
    {(⟨!₂[1, 0], zero_le_one⟩ : EuclideanHalfSpace 2)}⟩, by simp⟩

/-- **Non-example**.  A generalized marked surface on the closed half-plane whose only marked
point is `(1, 0)`, off the boundary line, is not a marked surface. -/
theorem not_isMarkedSurface_halfPlane_interior
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) =
      {(⟨!₂[1, 0], zero_le_one⟩ : EuclideanHalfSpace 2)}) :
    ¬ S.IsMarkedOnBoundary := by
  intro hS
  rw [isMarkedSurface_halfPlane_iff] at hS
  have hmem : (⟨!₂[1, 0], zero_le_one⟩ : EuclideanHalfSpace 2) ∈ S.marked := by
    have : (⟨!₂[1, 0], zero_le_one⟩ : EuclideanHalfSpace 2) ∈
        (S.marked : Set (EuclideanHalfSpace 2)) := by
      rw [h]
      exact Set.mem_singleton _
    exact this
  have h1 := hS _ hmem
  simp at h1

/-- The marked points of a generalized marked surface on the closed half-plane are finitely
many: the whole boundary line cannot be marked. -/
theorem marked_ne_boundary_halfPlane (S : PointedSurface (EuclideanHalfSpace 2)) :
    (S.marked : Set (EuclideanHalfSpace 2)) ≠ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro h
  exact infinite_boundary_halfPlane (h ▸ S.marked.finite_toSet)

/-- The two orientations of the closed half-plane give two different generalized marked surfaces
with the same marked points. -/
theorem exists_halfPlane_ne :
    ∃ S S' : PointedSurface (EuclideanHalfSpace 2), S.marked = S'.marked ∧ S ≠ S' := by
  obtain ⟨S, -, -⟩ := exists_halfPlane_pair
  obtain ⟨S', hS', hm, -⟩ := exists_orientation_eq_neg S
  exact ⟨S', S, hm, ne_of_orientation_eq_neg hS'⟩

/-- **Non-example.**  The closed half-plane, which is not compact, carries no generalized marked
surface. -/
theorem isEmpty_generalized_halfPlane :
    IsEmpty (GeneralizedMarkedSurface (EuclideanHalfSpace 2)) :=
  ⟨fun T => connectedSpace_halfPlane_and_not_compactSpace.2 T.compactSpace⟩

end HalfPlane

end Skein.GeneralizedMarkedSurfaceSanity
