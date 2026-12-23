/-
Tests for the orientation of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.Orientation
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.TwicePuncturedDisc

/-!
# Tests for the orientation of the twice-punctured disc

The orientation at a point is that of the plane: the standard basis `e₀, e₁` is positive, the
basis `e₁, e₀` is negative, a basis is positive exactly when its determinant is positive, and a
vector followed by its counterclockwise quarter turn is positive.  The inclusion into the plane
preserves orientation and does not reverse it; the orientation is the only one with this
property; it differs from its opposite.  Of the symmetries of the disc, the half-turn about the
centre, which exchanges the two holes, preserves orientation, and the reflection in the
horizontal axis reverses it.  The exchange of the two coordinates of the plane reverses
orientation as well.
-/

namespace Skein.TwicePuncturedDisc.OrientationSanity

open scoped Manifold
open Manifold TopologicalSpace Module

/-- At every point of the interior of the twice-punctured disc the orientation is the standard
orientation of the plane at that point. -/
theorem orientation_toFun (x : Opens.interior twicePuncturedDisc) :
    orientation.toFun x =
      (Manifold.Orientation.euclidean 2).toFun (x : EuclideanSpace ℝ (Fin 2)) :=
  rfl

/-- The inclusion of the interior of the twice-punctured disc into the plane preserves
orientation. -/
theorem preserves_subtype_val :
    orientation.Preserves (Manifold.Orientation.euclidean 2)
      (Subtype.val : Opens.interior twicePuncturedDisc → EuclideanSpace ℝ (Fin 2)) :=
  Orientation.restrictOpens_preserves _ _

/-- The inclusion of the interior of the twice-punctured disc into the plane does not reverse
orientation. -/
theorem not_reverses_subtype_val :
    ¬ orientation.Reverses (Manifold.Orientation.euclidean 2)
      (Subtype.val : Opens.interior twicePuncturedDisc → EuclideanSpace ℝ (Fin 2)) := fun h =>
  (preserves_subtype_val ⟨0, zero_mem_interior_twicePuncturedDisc⟩).not_neg
    (h ⟨0, zero_mem_interior_twicePuncturedDisc⟩)

/-- The orientation of the interior of the twice-punctured disc is the only one for which the
inclusion into the plane preserves orientation. -/
theorem eq_orientation_of_preserves
    {o : Manifold.Orientation (𝓡 2) (Opens.interior twicePuncturedDisc)}
    (h : o.Preserves (Manifold.Orientation.euclidean 2)
      (Subtype.val : Opens.interior twicePuncturedDisc → EuclideanSpace ℝ (Fin 2))) :
    o = orientation :=
  Orientation.eq_restrictOpens_of_preserves h

/-- The opposite orientation is a different orientation of the interior of the twice-punctured
disc. -/
theorem neg_orientation_ne : -orientation ≠ orientation := by
  intro h
  refine not_reverses_subtype_val (Orientation.neg_preserves_iff.1 ?_)
  rw [h]
  exact preserves_subtype_val

/-- At every point of the interior of the twice-punctured disc the standard basis `e₀, e₁` of
the plane, in this order, is a positive basis of the tangent space. -/
theorem orientation_toFun_eq_basisFun (x : Opens.interior twicePuncturedDisc) :
    orientation.toFun x =
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation := by
  rw [Basis.orientation_reindex]
  rfl

/-- At every point of the interior of the twice-punctured disc a basis `v₀, v₁` of the plane is
a positive basis of the tangent space exactly when the determinant
`v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0` of its coordinates is positive. -/
theorem orientation_toFun_eq_iff_det_pos (x : Opens.interior twicePuncturedDisc)
    (v : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    orientation.toFun x =
        (v.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation ↔
      0 < v 0 0 * v 1 1 - v 0 1 * v 1 0 := by
  have key : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
        (v.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation ↔
      0 < v 0 0 * v 1 1 - v 0 1 * v 1 0 := by
    rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.det_apply,
      Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, Function.comp_apply, Basis.reindex_apply,
      Equiv.symm_apply_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rw [mul_comm (v 1 0)]
  refine Iff.trans ?_ key
  rw [orientation_toFun_eq_basisFun]
  exact Iff.rfl

/-- At every point of the interior of the twice-punctured disc the basis `e₁, e₀` of the plane,
the standard basis in the opposite order, is a negative basis of the tangent space. -/
theorem orientation_toFun_eq_neg_swap (x : Opens.interior twicePuncturedDisc) :
    orientation.toFun x =
      -(((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation := by
  refine (Basis.orientation_ne_iff_eq_neg _ (orientation.toFun x)).1 fun h => ?_
  have h1 := (orientation_toFun_eq_iff_det_pos x _).1 h
  simp [Basis.reindex_apply] at h1
  exact absurd h1 (by norm_num)

/-- At every point of the interior of the twice-punctured disc a basis of the plane whose second
vector is the first one turned counterclockwise by a quarter turn is a positive basis of the
tangent space: the counterclockwise direction of rotation is the positive one. -/
theorem orientation_toFun_eq_of_quarter_turn (x : Opens.interior twicePuncturedDisc)
    (v : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (h : v 1 = !₂[-(v 0 1), v 0 0]) :
    orientation.toFun x =
      (v.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation := by
  refine (orientation_toFun_eq_iff_det_pos x v).2 ?_
  have h0 : v 0 ≠ 0 := v.ne_zero 0
  have hne : ¬ (v 0 0 = 0 ∧ v 0 1 = 0) := fun h2 => h0 (by
    ext i
    fin_cases i
    · exact h2.1
    · exact h2.2)
  rw [h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, sub_neg_eq_add]
  by_contra hle
  refine hne ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0 0), sq_nonneg (v 0 1)]

/-- The half-turn `p ↦ -p` about the centre of the disc, the symmetry that exchanges the two
holes, preserves orientation: after the inclusion into the plane it carries the orientation of
the interior of the twice-punctured disc to the standard orientation of the plane. -/
theorem preserves_neg_subtype_val :
    orientation.Preserves (Manifold.Orientation.euclidean 2)
      (fun x : Opens.interior twicePuncturedDisc => -(x : EuclideanSpace ℝ (Fin 2))) := by
  intro x
  have hneg := (Orientation.euclidean_preserves_neg_iff 2).2 (by decide)
    (x : EuclideanSpace ℝ (Fin 2))
  exact Orientation.PreservesAt.comp hneg (preserves_subtype_val x)
    (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_id.neg)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

/-- The reflection of the plane in the horizontal axis, the line orthogonal to the vector
`(0, 1)`, sends the point `(a, b)` to `(a, -b)`. -/
theorem reflection_apply (p : EuclideanSpace ℝ (Fin 2)) :
    (Submodule.span ℝ {(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))})ᗮ.reflection p =
      !₂[p 0, -p 1] := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hn : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hi : inner ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) p = p 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  rw [hn, hi]
  ext i
  fin_cases i <;> simp
  ring

/-- The reflection `(a, b) ↦ (a, -b)` in the horizontal axis, the line through the centres of
the two holes, reverses orientation: after the inclusion into the plane it carries the
orientation of the interior of the twice-punctured disc to the opposite of the standard
orientation of the plane. -/
theorem reverses_reflection_subtype_val :
    orientation.Reverses (Manifold.Orientation.euclidean 2)
      (fun x : Opens.interior twicePuncturedDisc =>
        (!₂[(x : EuclideanSpace ℝ (Fin 2)) 0, -(x : EuclideanSpace ℝ (Fin 2)) 1] :
          EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun x : Opens.interior twicePuncturedDisc =>
      (!₂[(x : EuclideanSpace ℝ (Fin 2)) 0, -(x : EuclideanSpace ℝ (Fin 2)) 1] :
        EuclideanSpace ℝ (Fin 2))) =
      (Submodule.span ℝ {(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))})ᗮ.reflection ∘ Subtype.val :=
    funext fun x => (reflection_apply _).symm
  rw [hfun]
  intro x
  have hv : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp at h1
  have href := Orientation.euclidean_reverses_reflection (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) hv
    (x : EuclideanSpace ℝ (Fin 2))
  exact Orientation.PreservesAt.comp href (preserves_subtype_val x)
    (mdifferentiableAt_iff_differentiableAt.2
      ((Submodule.span ℝ {(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))})ᗮ.reflection.differentiableAt))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

/-- The reflection of the plane in the diagonal, the line orthogonal to the vector `(1, -1)`,
sends the point `(a, b)` to `(b, a)`. -/
theorem reflection_diagonal_apply (p : EuclideanSpace ℝ (Fin 2)) :
    (Submodule.span ℝ {(!₂[1, -1] : EuclideanSpace ℝ (Fin 2))})ᗮ.reflection p =
      !₂[p 1, p 0] := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hn : ‖(!₂[1, -1] : EuclideanSpace ℝ (Fin 2))‖ = √2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hi : inner ℝ (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) p = p 0 - p 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hn, hi]
  ext i
  fin_cases i <;> simp [h2] <;> ring

/-- The exchange `(a, b) ↦ (b, a)` of the two coordinates of the plane reverses orientation:
after the inclusion into the plane it carries the orientation of the interior of the
twice-punctured disc to the opposite of the standard orientation of the plane.  So the order of
the two coordinate directions matters for the orientation. -/
theorem reverses_swap_subtype_val :
    orientation.Reverses (Manifold.Orientation.euclidean 2)
      (fun x : Opens.interior twicePuncturedDisc =>
        (!₂[(x : EuclideanSpace ℝ (Fin 2)) 1, (x : EuclideanSpace ℝ (Fin 2)) 0] :
          EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun x : Opens.interior twicePuncturedDisc =>
      (!₂[(x : EuclideanSpace ℝ (Fin 2)) 1, (x : EuclideanSpace ℝ (Fin 2)) 0] :
        EuclideanSpace ℝ (Fin 2))) =
      (Submodule.span ℝ {(!₂[1, -1] : EuclideanSpace ℝ (Fin 2))})ᗮ.reflection ∘ Subtype.val :=
    funext fun x => (reflection_diagonal_apply _).symm
  rw [hfun]
  intro x
  have hv : (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h1
  have href := Orientation.euclidean_reverses_reflection (!₂[1, -1] : EuclideanSpace ℝ (Fin 2)) hv
    (x : EuclideanSpace ℝ (Fin 2))
  exact Orientation.PreservesAt.comp href (preserves_subtype_val x)
    (mdifferentiableAt_iff_differentiableAt.2
      ((Submodule.span ℝ {(!₂[1, -1] : EuclideanSpace ℝ (Fin 2))})ᗮ.reflection.differentiableAt))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

end Skein.TwicePuncturedDisc.OrientationSanity
