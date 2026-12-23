import Canon.Published.Hyperbolic.HorizontalTranslation

/-!
# Tests for the horizontal translations

The translation by `v` adds `v` to the horizontal coordinates and keeps the height. Translations
compose by adding their vectors. The translation by a vector other than `0` is parabolic: it moves
every point of hyperbolic space, and some points by arbitrarily small distances.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)

namespace Published.Hyperbolic

namespace HorizontalTranslationSanity

variable {n : ℕ}

/-- The translation by `v` adds `vᵢ` to the horizontal coordinate `xᵢ`. -/
theorem horizontalTranslation_castSucc (v : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n)
    (i : Fin n) : (horizontalTranslation v x).1 i.castSucc = x.1 i.castSucc + v i := by
  change x.1 i.castSucc + Fin.snoc (α := fun _ => ℝ) v 0 i.castSucc = _
  rw [Fin.snoc_castSucc]

/-- The translations keep the height. -/
theorem height_horizontalTranslation (v : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n) :
    (horizontalTranslation v x).height = x.height := by
  change x.1 (Fin.last n) + Fin.snoc (α := fun _ => ℝ) v 0 (Fin.last n) = _
  rw [Fin.snoc_last, add_zero]
  rfl

/-- The translation by `(1, 2)` moves the point `(3, 4, 5)` of hyperbolic 3-space to `(4, 6, 5)`. -/
theorem horizontalTranslation_one_two :
    (horizontalTranslation !₂[1, 2]
      (⟨!₂[3, 4, 5], show (0 : ℝ) < 5 by norm_num⟩ : HalfSpaceModel 2)).1 = !₂[4, 6, 5] := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact (horizontalTranslation_castSucc _ _ 0).trans (by norm_num)
  · exact (horizontalTranslation_castSucc _ _ 1).trans (by norm_num)
  · exact height_horizontalTranslation _ _

/-- The translation by `v + w` is the translation by `v` followed by the translation by `w`. -/
theorem horizontalTranslation_add (v w : EuclideanSpace ℝ (Fin n)) :
    horizontalTranslation (v + w) = (horizontalTranslation v).trans (horizontalTranslation w) := by
  refine IsometryEquiv.ext fun x => Subtype.ext (PiLp.ext fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    exact (height_horizontalTranslation _ x).trans
      ((height_horizontalTranslation w _).trans (height_horizontalTranslation v x)).symm
  | cast i =>
    rw [horizontalTranslation_castSucc, IsometryEquiv.trans_apply, horizontalTranslation_castSucc,
      horizontalTranslation_castSucc, PiLp.add_apply, add_assoc]

/-- The translation by a vector `v` moves the point `x` by the distance `d` with
`cosh d = 1 + |v|² / (2 xₙ²)`. -/
theorem cosh_dist_horizontalTranslation (v : EuclideanSpace ℝ (Fin n)) (x : HalfSpaceModel n) :
    Real.cosh (dist x (horizontalTranslation v x)) = 1 + ‖v‖ ^ 2 / (2 * x.height ^ 2) := by
  have h : ‖x.1 - (horizontalTranslation v x).1‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 := height_horizontalTranslation v x
    simp only [HalfSpaceModel.height] at h1
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp [horizontalTranslation_castSucc, h1]
  rw [HalfSpaceModel.cosh_dist, h, height_horizontalTranslation, mul_assoc, ← sq]

/-- The translation by a vector other than `0` is parabolic: no point of hyperbolic space is fixed,
and the distance by which a point is moved has infimum `0`. -/
theorem parabolic_horizontalTranslation {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    (∀ x, horizontalTranslation v x ≠ x) ∧
      ∀ ε > 0, ∃ x, dist x (horizontalTranslation v x) < ε := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  constructor
  · intro x hx
    have hx' : 0 < x.height := x.2
    have h := cosh_dist_horizontalTranslation v x
    rw [hx, dist_self, Real.cosh_zero, left_eq_add] at h
    exact (by positivity : 0 < ‖v‖ ^ 2 / (2 * x.height ^ 2)).ne' h
  · intro ε hε
    have h1 : 0 < Real.cosh ε - 1 := sub_pos.2 (Real.one_lt_cosh.2 hε.ne')
    have h2 : 0 < ‖v‖ / √(Real.cosh ε - 1) := by positivity
    obtain ⟨x, hx⟩ : ∃ x : HalfSpaceModel n, x.height = ‖v‖ / √(Real.cosh ε - 1) :=
      ⟨⟨EuclideanSpace.single (Fin.last n) (‖v‖ / √(Real.cosh ε - 1)), by simpa using h2⟩,
        by simp [HalfSpaceModel.height]⟩
    refine ⟨x, (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg hε.le).1 ?_⟩
    rw [cosh_dist_horizontalTranslation, hx, div_pow, Real.sq_sqrt h1.le]
    field_simp
    linarith

end HorizontalTranslationSanity

end Published.Hyperbolic

end
