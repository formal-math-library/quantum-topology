/-
Tests for marked surfaces.
-/
import Canon.Skein.MarkedSurface
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# Tests for marked surfaces

General properties of `Skein.MarkedSurface`, and examples on the closed half-plane, on the closed
unit disc and on two disjoint copies of either.

* The marked points are finitely many boundary points: they form a closed discrete set that
  avoids the interior, and a surface without boundary has none.  Marked points may be forgotten,
  and finitely many more boundary points may be marked.
* Nothing else is asked: a surface with a set of points carries a structure of marked surface
  exactly when the surface is orientable and the set is a finite subset of the boundary.  The
  orientation is the only datum; on a connected surface, the setting of Przytycki and Sikora,
  there are exactly two structures, which differ by the reversal of the orientation.
* The marked surfaces are the disjoint unions of the connected ones of Przytycki and Sikora, with
  finitely many marked points in all.
* The closed half-plane with a set of marked points is a marked surface exactly when the set is
  a finite subset of the boundary line, and the closed unit disc exactly when the set is a finite
  subset of the unit circle.  A point off the boundary, the whole boundary line and a sequence
  of boundary points cannot be marked.
* The closed unit disc is compact and connected, a marked surface for Przytycki and Sikora and
  for Muller.  The closed half-plane is connected and not compact, and two disjoint copies of
  the closed unit disc are compact and not connected: both are marked surfaces here.  Two
  disjoint copies of the closed half-plane carry more than two structures of marked surface.
-/

namespace Skein.MarkedSurfaceSanity

open Set Module
open scoped Manifold ContDiff

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- Two marked surface structures on the same surface with the same marked points are equal as
soon as they have the same orientation: the orientation is the only datum. -/
theorem eq_of_orientation_eq {S S' : MarkedSurface F B} (h : S.orientation = S'.orientation) :
    S = S' := by
  cases S
  cases S'
  simp only [MarkedSurface.mk.injEq]
  exact h

/-- The marked points avoid the interior of the surface. -/
theorem disjoint_interior (S : MarkedSurface F B) : Disjoint B ((𝓡∂ 2).interior F) :=
  Set.disjoint_left.2 fun x hx =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 (S.subset_boundary hx)

/-- The set of marked points is closed. -/
theorem isClosed (S : MarkedSurface F B) : IsClosed B :=
  S.finite.isClosed

/-- The set of marked points is discrete. -/
theorem discreteTopology (S : MarkedSurface F B) : DiscreteTopology B :=
  haveI := S.finite.to_subtype
  inferInstance

/-- Forgetting some of the marked points gives a marked surface with the same orientation. -/
theorem exists_subset (S : MarkedSurface F B) {B' : Set F} (h : B' ⊆ B) :
    ∃ S' : MarkedSurface F B', S'.orientation = S.orientation :=
  ⟨⟨S.orientation, S.finite.subset h, h.trans S.subset_boundary⟩, rfl⟩

/-- Forgetting all the marked points gives a marked surface: the surface itself. -/
theorem nonempty_empty (S : MarkedSurface F B) : Nonempty (MarkedSurface F ∅) :=
  ⟨⟨S.orientation, Set.finite_empty, Set.empty_subset _⟩⟩

/-- Marking finitely many more boundary points gives a marked surface. -/
theorem exists_union (S : MarkedSurface F B) {B' : Set F} (hfin : B'.Finite)
    (hB' : ∀ x ∈ B', (𝓡∂ 2).IsBoundaryPoint x) :
    ∃ S' : MarkedSurface F (B ∪ B'), S'.orientation = S.orientation :=
  ⟨⟨S.orientation, S.finite.union hfin, Set.union_subset S.subset_boundary hB'⟩, rfl⟩

/-- The surface with the reversed orientation and the same marked points is a marked surface. -/
theorem exists_orientation_eq_neg (S : MarkedSurface F B) :
    ∃ S' : MarkedSurface F B, S'.orientation = -S.orientation :=
  ⟨⟨-S.orientation, S.finite, S.subset_boundary⟩, rfl⟩

/-- Reversing the orientation changes the marked surface, unless the surface is empty. -/
theorem ne_of_orientation_eq_neg [Nonempty F] {S S' : MarkedSurface F B}
    (h : S'.orientation = -S.orientation) : S' ≠ S := by
  rintro rfl
  obtain ⟨x⟩ := ‹Nonempty F›
  have h1 := congrArg (fun o => o.toFun x) h
  simp only [Manifold.Orientation.neg_toFun] at h1
  exact Module.Ray.ne_neg_self _ h1

/-- **Nothing else is asked.**  A surface `F` with a set `B` of points carries a structure of
marked surface exactly when `F` is orientable and `B` is a finite subset of the boundary of `F`.
This holds in particular for the connected surfaces of Przytycki and Sikora and for the compact
surfaces of Muller. -/
theorem nonempty_iff :
    Nonempty (MarkedSurface F B) ↔
      Manifold.IsOrientableB (𝓡∂ 2) F ∧ B.Finite ∧ B ⊆ (𝓡∂ 2).boundary F :=
  ⟨fun ⟨S⟩ => ⟨⟨S.orientation⟩, S.finite, S.subset_boundary⟩,
    fun ⟨⟨o⟩, hfin, hB⟩ => ⟨⟨o, hfin, hB⟩⟩⟩

/-- On a connected surface, two structures of marked surface with the same marked points have
the same orientation or opposite orientations. -/
theorem orientation_eq_or_eq_neg [ConnectedSpace F] (S S' : MarkedSurface F B) :
    S'.orientation = S.orientation ∨ S'.orientation = -S.orientation :=
  Manifold.Orientation.eq_or_eq_neg _ _

/-- **The connected case.**  A connected surface with marked points, as Przytycki and Sikora
consider, carries exactly two structures of marked surface, one for each of its two
orientations. -/
theorem natCard_eq_two [ConnectedSpace F] (S : MarkedSurface F B) :
    Nat.card (MarkedSurface F B) = 2 := by
  obtain ⟨S', hS'⟩ := exists_orientation_eq_neg S
  have hne : S' ≠ S := ne_of_orientation_eq_neg hS'
  rw [Nat.card_eq_two_iff]
  refine ⟨S, S', hne.symm, ?_⟩
  ext T
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases orientation_eq_or_eq_neg S T with h | h
  · exact Or.inl (eq_of_orientation_eq h)
  · exact Or.inr (eq_of_orientation_eq (h.trans hS'.symm))

/-- A surface without boundary has no marked points. -/
theorem eq_empty_of_boundaryless [BoundarylessManifold (𝓡∂ 2) F] (S : MarkedSurface F B) :
    B = ∅ := by
  have h := S.subset_boundary
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact Set.subset_empty_iff.1 h

/-- Infinitely many points cannot be marked. -/
theorem isEmpty_of_infinite (h : B.Infinite) : IsEmpty (MarkedSurface F B) :=
  ⟨fun S => h S.finite⟩

/-- **The components.**  A surface with a set of points is a marked surface exactly when there are
finitely many points and every connected component, with the points on it, is a marked surface.  So
the marked surfaces are the disjoint unions of the connected ones, those of Przytycki and Sikora,
with finitely many marked points in all. -/
theorem nonempty_iff_components :
    Nonempty (MarkedSurface F B) ↔ B.Finite ∧ ∀ (U : TopologicalSpace.Opens F) (x : F),
      (U : Set F) = connectedComponent x → Nonempty (MarkedSurface U (Subtype.val ⁻¹' B)) := by
  refine ⟨fun ⟨S⟩ => ⟨S.finite, fun U x _ => ⟨⟨S.orientation.restrictOpens U,
    S.finite.preimage Subtype.val_injective.injOn, ?_⟩⟩⟩, fun ⟨hB, h⟩ => ?_⟩
  · rw [ModelWithCorners.boundary_open]
    exact preimage_mono S.subset_boundary
  have : LocallyConnectedSpace F := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F
  let C (x : F) : TopologicalSpace.Opens F := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let S (U : TopologicalSpace.Opens F) (hU : ∃ x, (U : Set F) = connectedComponent x) :
    MarkedSurface U (Subtype.val ⁻¹' B) := (h U hU.choose hU.choose_spec).some
  let t (x : F) : _root_.Orientation ℝ (TangentSpace (𝓡∂ 2) x)
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (S (C x) ⟨x, rfl⟩).orientation.toFun ⟨x, mem_connectedComponent⟩
  have key (U : TopologicalSpace.Opens F) (hU) (x : F) (hx : x ∈ U) (hxU : C x = U) :
      t x = (S U hU).orientation.toFun ⟨x, hx⟩ := by
    subst hxU
    rfl
  refine ⟨⟨⟨t, fun x₀ => ?_⟩, hB, fun b hb => ?_⟩⟩
  · have ho := (S (C x₀) ⟨x₀, rfl⟩).orientation.locally_const ⟨x₀, mem_connectedComponent⟩
    rw [← (C x₀).isOpenEmbedding'.map_nhds_eq ⟨x₀, mem_connectedComponent⟩, Filter.eventually_map]
    filter_upwards [ho] with x ⟨A, hA, hAo⟩
    refine ⟨A, fun v => ?_, ?_⟩
    · have hv := hA v
      rw [Manifold.tangentCoordChange_opens] at hv
      exact hv
    rw [key (C x₀) ⟨x₀, rfl⟩ x x.2 (TopologicalSpace.Opens.ext (connectedComponent_eq x.2).symm)]
    exact hAo
  · have hb' := (S (C b) ⟨b, rfl⟩).subset_boundary (a := ⟨b, mem_connectedComponent⟩) hb
    rwa [ModelWithCorners.boundary_open] at hb'

end General

section HalfPlane

/-- The closed half-plane is a Hausdorff space. -/
theorem t2Space_halfPlane : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The closed half-plane has a countable basis of open sets. -/
theorem secondCountableTopology_halfPlane : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

attribute [local instance] t2Space_halfPlane secondCountableTopology_halfPlane

/-- The boundary of the closed half-plane is the line where the first coordinate vanishes. -/
theorem boundary_halfPlane :
    (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = {x | x.1 0 = 0} := by
  ext x
  exact SurfaceDiagram.isBoundaryPoint_halfSpace_iff x

/-- **Example.**  The closed half-plane with a set `B` of marked points is a marked surface
exactly when `B` is a finite subset of the boundary line. -/
theorem nonempty_halfPlane_iff (B : Set (EuclideanHalfSpace 2)) :
    Nonempty (MarkedSurface (EuclideanHalfSpace 2) B) ↔ B.Finite ∧ ∀ x ∈ B, x.1 0 = 0 := by
  constructor
  · rintro ⟨S⟩
    refine ⟨S.finite, fun x hx => ?_⟩
    have h := S.subset_boundary hx
    rw [boundary_halfPlane] at h
    exact h
  · rintro ⟨hfin, hB⟩
    refine ⟨⟨Manifold.Orientation.ofModel (𝓡∂ 2)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation, hfin, fun x hx => ?_⟩⟩
    rw [boundary_halfPlane]
    exact hB x hx

/-- **Example.**  The closed half-plane without marked points is a marked surface. -/
theorem nonempty_halfPlane_empty : Nonempty (MarkedSurface (EuclideanHalfSpace 2) ∅) :=
  (nonempty_halfPlane_iff ∅).2 ⟨Set.finite_empty, fun _ hx => absurd hx (Set.notMem_empty _)⟩

/-- **Example.**  The closed half-plane with two marked points on its boundary line, the points
`(0, 0)` and `(0, 1)`, is a marked surface. -/
theorem nonempty_halfPlane_pair :
    Nonempty (MarkedSurface (EuclideanHalfSpace 2)
      {(⟨!₂[0, 0], le_refl _⟩ : EuclideanHalfSpace 2), ⟨!₂[0, 1], le_refl _⟩}) := by
  refine (nonempty_halfPlane_iff _).2 ⟨Set.toFinite _, fun x hx => ?_⟩
  rcases hx with rfl | rfl <;> rfl

/-- The two orientations of the closed half-plane give two different marked surfaces with the
same marked points. -/
theorem exists_halfPlane_ne :
    ∃ S S' : MarkedSurface (EuclideanHalfSpace 2) ∅, S ≠ S' := by
  obtain ⟨S⟩ := nonempty_halfPlane_empty
  obtain ⟨S', hS'⟩ := exists_orientation_eq_neg S
  exact ⟨S', S, ne_of_orientation_eq_neg hS'⟩

/-- **Non-example.**  A point off the boundary line of the closed half-plane cannot be marked. -/
theorem isEmpty_halfPlane_interior (p : EuclideanHalfSpace 2) (hp : 0 < p.1 0) :
    IsEmpty (MarkedSurface (EuclideanHalfSpace 2) {p}) := by
  refine ⟨fun S => ?_⟩
  have h := ((nonempty_halfPlane_iff {p}).1 ⟨S⟩).2 p rfl
  exact hp.ne' h

/-- The boundary line of the closed half-plane is infinite. -/
theorem infinite_boundary_halfPlane :
    ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)).Infinite := by
  rw [boundary_halfPlane]
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (⟨!₂[0, (n : ℝ)], le_refl _⟩ : EuclideanHalfSpace 2)) ?_ fun n => rfl
  intro m n h
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
  simpa using h1

/-- **Non-example.**  The closed half-plane with its whole boundary line marked is not a marked
surface: there are infinitely many marked points. -/
theorem isEmpty_halfPlane_boundary :
    IsEmpty (MarkedSurface (EuclideanHalfSpace 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))) :=
  isEmpty_of_infinite infinite_boundary_halfPlane

/-- **Non-example.**  The closed half-plane with the boundary points `(0, n)`, for all natural
numbers `n`, marked is not a marked surface: a marked surface has finitely many marked points,
not a sequence of them. -/
theorem isEmpty_halfPlane_range_nat :
    IsEmpty (MarkedSurface (EuclideanHalfSpace 2)
      (Set.range fun n : ℕ => (⟨!₂[0, (n : ℝ)], le_refl _⟩ : EuclideanHalfSpace 2))) := by
  refine isEmpty_of_infinite (Set.infinite_range_of_injective ?_)
  intro m n h
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
  simpa using h1

/-- The closed half-plane is connected and not compact: with finitely many marked points on its
boundary line it is a marked surface in the sense of Przytycki and Sikora, and of the present
notion, though not one of the compact surfaces of Muller. -/
theorem connectedSpace_halfPlane_and_not_compactSpace :
    ConnectedSpace (EuclideanHalfSpace 2) ∧ ¬ CompactSpace (EuclideanHalfSpace 2) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have hc : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 := hC _ ⟨(⟨!₂[0, (n : ℝ)], le_refl _⟩ : EuclideanHalfSpace 2), rfl⟩
  have h2 : ‖((n : ℕ) : ℝ)‖ ≤ C := h1
  rw [Real.norm_natCast] at h2
  exact absurd hn (not_lt.2 h2)

/-- **Example.**  Two disjoint copies of the closed half-plane, without marked points, form a
marked surface: a marked surface need not be connected.  Orienting the two half-planes
independently gives more than two structures, among them three different ones. -/
theorem exists_sum_halfPlane_ne :
    ∃ S₁ S₂ S₃ : MarkedSurface (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ∅,
      S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ := by
  have o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
    Manifold.Orientation.ofModel (𝓡∂ 2)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hne : -o.toFun default ≠ o.toFun default := fun h => Module.Ray.ne_neg_self _ h.symm
  refine ⟨⟨o.sum o, Set.finite_empty, Set.empty_subset _⟩,
    ⟨o.sum (-o), Set.finite_empty, Set.empty_subset _⟩,
    ⟨(-o).sum o, Set.finite_empty, Set.empty_subset _⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun S : MarkedSurface (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2)
      ∅ => S.orientation.toFun (Sum.inr default)) h
    exact hne h1.symm
  · have h1 := congrArg (fun S : MarkedSurface (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2)
      ∅ => S.orientation.toFun (Sum.inl default)) h
    exact hne h1.symm
  · have h1 := congrArg (fun S : MarkedSurface (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2)
      ∅ => S.orientation.toFun (Sum.inl default)) h
    exact hne h1.symm

end HalfPlane

section Disc

/-- **Example.**  The closed unit disc with a set `B` of marked points is a marked surface
exactly when `B` is a finite subset of the unit circle. -/
theorem nonempty_disc_iff (B : Set (Manifold.ClosedBall 2)) :
    Nonempty (MarkedSurface (Manifold.ClosedBall 2) B) ↔ B.Finite ∧ ∀ x ∈ B, ‖x.val‖ = 1 := by
  constructor
  · rintro ⟨S⟩
    refine ⟨S.finite, fun x hx => ?_⟩
    exact (Manifold.ClosedBall.isBoundaryPoint_iff x).1 (S.subset_boundary hx)
  · rintro ⟨hfin, hB⟩
    exact ⟨⟨Manifold.ClosedBall.orientation 2, hfin,
      fun x hx => (Manifold.ClosedBall.isBoundaryPoint_iff x).2 (hB x hx)⟩⟩

/-- **Example.**  The closed unit disc with one marked point on the unit circle is a marked
surface, compact and connected: a marked surface for Przytycki and Sikora and for Muller. -/
theorem nonempty_disc_singleton (p : Manifold.ClosedBall 2) (hp : ‖p.val‖ = 1) :
    Nonempty (MarkedSurface (Manifold.ClosedBall 2) {p}) ∧
      CompactSpace (Manifold.ClosedBall 2) ∧ ConnectedSpace (Manifold.ClosedBall 2) :=
  ⟨(nonempty_disc_iff {p}).2 ⟨Set.finite_singleton p, fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact hp⟩, inferInstance, inferInstance⟩

/-- **Non-example.**  A point inside the unit circle cannot be marked on the closed unit
disc. -/
theorem isEmpty_disc_interior (p : Manifold.ClosedBall 2) (hp : ‖p.val‖ < 1) :
    IsEmpty (MarkedSurface (Manifold.ClosedBall 2) {p}) :=
  ⟨fun S => hp.ne (((nonempty_disc_iff {p}).1 ⟨S⟩).2 p rfl)⟩

/-- **Example.**  Two disjoint copies of the closed unit disc, without marked points, form a
marked surface, compact and not connected: one of the marked surfaces of Muller, outside the
connected ones of Przytycki and Sikora. -/
theorem nonempty_sum_disc :
    Nonempty (MarkedSurface (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) ∅) ∧
      CompactSpace (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) ∧
      ¬ ConnectedSpace (Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) := by
  have o := Manifold.ClosedBall.orientation 2
  refine ⟨⟨⟨o.sum o, Set.finite_empty, Set.empty_subset _⟩⟩, inferInstance, fun h => ?_⟩
  obtain ⟨x⟩ : Nonempty (Manifold.ClosedBall 2) := inferInstance
  have h1 : Set.range (Sum.inl : Manifold.ClosedBall 2 → Manifold.ClosedBall 2 ⊕
      Manifold.ClosedBall 2) = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨Sum.inl x, x, rfl⟩
  have h2 : (Sum.inr x : Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2) ∈
      Set.range (Sum.inl : Manifold.ClosedBall 2 → Manifold.ClosedBall 2 ⊕
        Manifold.ClosedBall 2) := by
    rw [h1]
    exact Set.mem_univ _
  obtain ⟨y, hy⟩ := h2
  exact Sum.inl_ne_inr hy

end Disc

end Skein.MarkedSurfaceSanity
