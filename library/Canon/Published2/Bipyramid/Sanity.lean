/-
Tests for bipyramids in triangulations.
-/
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Lemmas.TuraevViro.IdealExamples
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Published2.Bipyramid

/-!
# Tests for bipyramids in triangulations

There is a bipyramid wherever two distinct tetrahedra are glued along a face, so in the
triangulation of the complement of the figure-eight knot, but not in a triangulation by one
tetrahedron.  Every 2–3 move is made at a bipyramid.
-/

namespace Published2.BipyramidSanity

open Equiv TuraevViro TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- The bipyramid at which a 2–3 move is made. -/
def ofMove (m : TwoThreeMove T T') : Bipyramid T where
  tet := m.oldTet
  tet_injective := m.oldTet_injective
  order := m.oldOrder
  glue := m.glue_old

/-- The vertices of the common face have the numbers `1`, `2`, `3` in `T₄` and `0`, `1`, `2` in
`T₀`. -/
theorem sign_eq_of_succAbove (r : Perm (Fin 4))
    (h : ∀ w, w ≠ 0 → (missedOld 1).succAbove (r w) = (missedOld 0).succAbove w) :
    Perm.sign r = -1 := by
  revert r
  decide +kernel

/-- There is a bipyramid if and only if two distinct tetrahedra share a face. -/
theorem nonempty_bipyramid_iff :
    Nonempty (Bipyramid T) ↔ ∃ t a, (T.neighbourSide t a).1 ≠ t := by
  constructor
  · rintro ⟨B⟩
    have ha : (missedOld 0).succAbove (B.order 0 ((B.order 0).symm 0)) = 0 := by simp [missedOld]
    exact ⟨B.tet 0, _, fun h => zero_ne_one (B.tet_injective (h.symm.trans (B.glue _ ha).1))⟩
  · rintro ⟨t, a, h1⟩
    have hr : ∀ w : Fin 4, w ≠ 0 →
        (missedOld 1).succAbove ((finRotate 4)⁻¹ w) = (missedOld 0).succAbove w := by
      decide +kernel
    refine ⟨{
      tet := ![t, (T.neighbourSide t a).1]
      tet_injective := ?_
      order := ![swap a 0, (finRotate 4)⁻¹ * swap a 0 * (T.gluingPerm t a)⁻¹]
      glue := fun a' ha' => ?_ }⟩
    · intro i j h
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd h.symm h1, absurd h h1, rfl]
    · obtain rfl : a' = a := (swap a 0).injective (Fin.succAbove_right_injective (ha'.trans (by
        rw [swap_apply_left]; rfl)))
      refine ⟨rfl, fun v hv => ?_⟩
      have := hr (swap a' 0 v) fun h =>
        hv ((swap a' 0).injective (h.trans (swap_apply_left _ _).symm))
      simpa using this

/-- Where the two tetrahedra are glued by an odd map, as in an oriented triangulation, the orders
`0`, `1`, `2`, `3` and `1`, `2`, `3`, `4` of the vertices have the same sign. -/
theorem sign_order_eq_iff (B : Bipyramid T) :
    Perm.sign (B.order 0) = Perm.sign (B.order 1) ↔
      Perm.sign (T.gluingPerm (B.tet 0) ((B.order 0).symm 0)) = -1 := by
  have ha : (missedOld 0).succAbove (B.order 0 ((B.order 0).symm 0)) = 0 := by simp [missedOld]
  have h3 := sign_eq_of_succAbove
    (B.order 1 * T.gluingPerm (B.tet 0) ((B.order 0).symm 0) * (B.order 0)⁻¹) fun w hw => by
      have := (B.glue _ ha).2 ((B.order 0).symm w) ((B.order 0).symm.injective.ne hw)
      rwa [Equiv.apply_symm_apply] at this
  rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv] at h3
  obtain h0 | h0 := Int.units_eq_one_or (Perm.sign (B.order 0)) <;>
    obtain h1 | h1 := Int.units_eq_one_or (Perm.sign (B.order 1)) <;> simp_all

/-- There is a bipyramid in the triangulation of the complement of the figure-eight knot. -/
theorem nonempty_bipyramid_figureEight : Nonempty (Bipyramid IdealExamples.figureEight) :=
  nonempty_bipyramid_iff.2 ⟨false, 0, by decide +kernel⟩

/-- There is none in a triangulation by one tetrahedron. -/
theorem isEmpty_bipyramid_rotatedTetrahedron : IsEmpty (Bipyramid rotatedTetrahedron) :=
  ⟨fun B => zero_ne_one (B.tet_injective rfl)⟩

end Published2.BipyramidSanity
