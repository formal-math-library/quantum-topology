/-
Tests of collaring diffeomorphisms.
-/
import Canon.Published2.CollarGluing.Collaring
import Canon.Published2.CollarGluing.Sanity

/-!
# Tests of collaring diffeomorphisms

Every compact face with a collar has a collaring diffeomorphism, so a manifold does not change when
a cylinder is attached to it; the smallest example is an interval attached to a half line.  A
collaring diffeomorphism takes the top of the cylinder to the old face, and two of them agree
outside the collar.  There is none if the attached manifold is not a cylinder, for instance if a
half line is attached to a half line.
-/

namespace Published2.CollaringSanity

noncomputable section

open Set Function Manifold CollarGluing
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W Z Y : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-- A cylinder over a compact manifold `Y` can be attached to every collar of `Y`, with a collaring
diffeomorphism. -/
theorem exists_collaring [T2Space W] [CompactSpace Y] {k : EuclideanHalfSpace 1 × Y → W}
    (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ k) (hi : Injective k)
    (hc : IsClosed (range fun y => k (0, y)))
    (e : (Icc (0 : ℝ) 1 × Y) ≃ₘ^∞⟮(𝓡∂ 1).prod J, I⟯ Z) :
    ∃ c : CollarGluing I J W Z Y, c.left = k ∧ Nonempty (Collaring c) := by
  obtain ⟨f, h1, h2, h3⟩ := exists_diffeomorph_attachCylinder hk hi hc e
  refine ⟨attachCylinder hk hi hc e, rfl, ⟨⟨e, fun t y => ⟨(bottomCollar (t, y)).1, rfl, ?_⟩, f,
    h1, fun y => ?_⟩⟩⟩
  · rintro rfl
    rw [bottomCollar_zero]
  · rintro _ (⟨t, rfl⟩ | ⟨s, rfl⟩)
    · obtain ⟨t', ht'⟩ := h2 (t, y)
      exact ⟨t', ht'.symm⟩
    · exact ⟨_, (h3 (s, y)).symm⟩

/-- An interval is attached to a half line, with a collaring diffeomorphism from the longer half line
to the given one. -/
theorem exists_collaring_halfLine : ∃ c : CollarGluing (𝓡∂ 1) (𝓡 0) (EuclideanHalfSpace 1)
    (Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 0)), c.left = Prod.fst ∧ Nonempty (Collaring c) := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have h : Bijective (Prod.fst : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 0) → Icc (0 : ℝ) 1) :=
    ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _), fun t => ⟨(t, 0), rfl⟩⟩
  exact exists_collaring CollarGluingSanity.halfLines.isLocalDiffeomorph_left
    CollarGluingSanity.halfLines.injective_left CollarGluingSanity.halfLines.isClosed_left
    ((isLocalDiffeomorph_fst_prod_euclidean_zero _ _ _).diffeomorphOfBijective h)

/-- A collaring diffeomorphism takes the top of the cylinder to the old face of the manifold. -/
theorem apply_top [BoundarylessManifold J Y] {c : CollarGluing I J W Z Y} (C : Collaring c) (y : Y) :
    C.toDiffeomorph (c.inr (C.cylinder (1, y))) = c.left (0, y) := by
  have h1 : I.IsBoundaryPoint (C.cylinder (1, y)) := by
    refine ((C.cylinder.isLocalDiffeomorph (1, y)).isBoundaryPoint_iff (by simp)).1 ?_
    have h : ((1, y) : Icc (0 : ℝ) 1 × Y) ∈ ((𝓡∂ 1).prod J).boundary _ := by
      rw [ModelWithCorners.boundary_prod, boundary_Icc]
      exact Or.inr ⟨Or.inr rfl, mem_univ y⟩
    exact h
  have h2 : C.cylinder (1, y) ∉ range fun y => c.right (0, y) := by
    rintro ⟨y', h⟩
    obtain ⟨s, h3, h4⟩ := C.exists_right_eq 0 y'
    have h5 : (s, y') = (1, y) := C.cylinder.injective (h3.symm.trans h)
    exact zero_ne_one ((h4 rfl).symm.trans (congrArg Prod.fst h5))
  have h3 := (((c.isLocalDiffeomorphAt_inr h2).comp I W
    (C.toDiffeomorph.isLocalDiffeomorph _)).isBoundaryPoint_iff (by simp)).1 h1
  obtain ⟨t, ht⟩ := C.mapsTo_fibre y (Or.inr ⟨1, rfl⟩)
  replace ht : c.left (t, y) = C.toDiffeomorph (c.inr (C.cylinder (1, y))) := ht
  have h4 : I.IsBoundaryPoint (c.left (t, y)) := by
    rw [ht]
    exact h3
  have h5 : ((t, y) : EuclideanHalfSpace 1 × Y) ∈ ((𝓡∂ 1).prod J).boundary _ :=
    ((c.isLocalDiffeomorph_left (t, y)).isBoundaryPoint_iff (by simp)).2 h4
  rw [ModelWithCorners.boundary_of_boundaryless_right, HalfPlaneEdge.boundary_halfLine] at h5
  have h6 : t = 0 := h5.1
  rw [← ht, h6]

/-- Two collaring diffeomorphisms agree outside the collar. -/
theorem apply_eq_apply {c : CollarGluing I J W Z Y} (C C' : Collaring c) {w : W}
    (hw : w ∉ range c.left) : C.toDiffeomorph (c.inl w) = C'.toDiffeomorph (c.inl w) := by
  rw [C.apply_inl w hw, C'.apply_inl w hw]

/-- A manifold that is not compact is no cylinder over a compact manifold. -/
theorem isEmpty_collaring [CompactSpace Y] [NoncompactSpace Z] (c : CollarGluing I J W Z Y) :
    IsEmpty (Collaring c) :=
  ⟨fun C => not_compactSpace_iff.2 ‹_› C.cylinder.toHomeomorph.compactSpace⟩

/-- Two half lines glued along their end points have no collaring diffeomorphism. -/
theorem isEmpty_collaring_halfLines : IsEmpty (Collaring CollarGluingSanity.halfLines) := by
  have : NoncompactSpace (EuclideanHalfSpace 1) := by
    refine ⟨fun h => ?_⟩
    obtain ⟨b, hb⟩ := (h.image continuous_halfLineCoord).bddAbove
    have h1 := hb ⟨halfLineMk (|b| + 1), mem_univ _, rfl⟩
    rw [halfLineCoord_mk_of_nonneg (by positivity)] at h1
    linarith [le_abs_self b]
  exact isEmpty_collaring _

end

end Published2.CollaringSanity
