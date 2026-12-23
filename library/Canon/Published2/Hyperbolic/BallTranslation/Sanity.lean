import Canon.Geometry.Hyperbolic.PoincareBall.LimitSet
import Canon.Published2.Hyperbolic.BallTranslation

/-!
# Tests for the hyperbolic translations of the ball

* A translation takes `0` to `b`, maps the ball and the sphere to themselves, and preserves the
  hyperbolic distance. The translation by `-b` is its inverse.
* On the diameter through `b` it is the addition of velocities `(s + t) / (1 + s t)`, and the two
  ends of the diameter are fixed.
* The translation of the plane by `(1/2, 0)` takes `(0, 1/2)` to `(10/17, 6/17)`.
-/

namespace Published2.BallTranslation.Sanity

open scoped RealInnerProductSpace

variable {n : ℕ} {b x y : EuclideanSpace ℝ (Fin n)}

/-- This is the library's Möbius translation. -/
theorem translation_eq (b x : EuclideanSpace ℝ (Fin n)) :
    translation b x = PoincareBall.moebiusTranslation b x := rfl

/-- The translation by `b` takes the centre to `b`. -/
theorem translation_zero (b : EuclideanSpace ℝ (Fin n)) : translation b 0 = b := by
  simp [translation, PoincareBall.moebiusTranslation]

/-- The denominator is positive on the closed ball. -/
theorem denom_pos (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) : 0 < 1 + 2 * ⟪b, x⟫ + ‖b‖ ^ 2 * ‖x‖ ^ 2 := by
  have h := (abs_le.mp (abs_real_inner_le_norm b x)).1
  nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg x), norm_nonneg b, norm_nonneg x,
    mul_le_mul_of_nonneg_left hx (norm_nonneg b)]

/-- The distance of the image from the sphere at infinity. -/
theorem one_sub_norm_sq (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) : 1 - ‖translation b x‖ ^ 2 =
    (1 - ‖b‖ ^ 2) * (1 - ‖x‖ ^ 2) / (1 + 2 * ⟪b, x⟫ + ‖b‖ ^ 2 * ‖x‖ ^ 2) := by
  have h := (denom_pos hb hx).ne'
  rw [translation, PoincareBall.moebiusTranslation, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm b x]
  field_simp
  ring

/-- A translation scales Euclidean distances by the factors at the two points. -/
theorem norm_sub_sq (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖translation b x - translation b y‖ ^ 2 = (1 - ‖b‖ ^ 2) ^ 2 * ‖x - y‖ ^ 2 /
      ((1 + 2 * ⟪b, x⟫ + ‖b‖ ^ 2 * ‖x‖ ^ 2) * (1 + 2 * ⟪b, y⟫ + ‖b‖ ^ 2 * ‖y‖ ^ 2)) := by
  have h := (denom_pos hb hx).ne'
  have h' := (denom_pos hb hy).ne'
  rw [norm_sub_sq_real, norm_sub_sq_real, ← sub_sub_cancel 1 (‖translation b x‖ ^ 2),
    ← sub_sub_cancel 1 (‖translation b y‖ ^ 2), one_sub_norm_sq hb hx, one_sub_norm_sq hb hy,
    translation, translation, PoincareBall.moebiusTranslation, PoincareBall.moebiusTranslation]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm b x]
  field_simp
  ring

/-- The translation by `-b` is the inverse of the translation by `b`. -/
theorem translation_neg (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) : translation (-b) (translation b x) = x := by
  have h := (denom_pos hb hx).ne'
  have hb' : 1 - ‖b‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg b]
  have h₁ : ‖translation b x‖ ^ 2 = (2 * ⟪b, x⟫ + ‖x‖ ^ 2 + ‖b‖ ^ 2) /
      (1 + 2 * ⟪b, x⟫ + ‖b‖ ^ 2 * ‖x‖ ^ 2) := by
    rw [← sub_sub_cancel 1 (‖translation b x‖ ^ 2), one_sub_norm_sq hb hx]
    field_simp
    ring
  have h₂ : ⟪-b, translation b x⟫ = -((1 - ‖b‖ ^ 2) * ⟪b, x⟫ +
      (1 + 2 * ⟪b, x⟫ + ‖x‖ ^ 2) * ‖b‖ ^ 2) / (1 + 2 * ⟪b, x⟫ + ‖b‖ ^ 2 * ‖x‖ ^ 2) := by
    rw [translation, PoincareBall.moebiusTranslation, inner_neg_left, inner_smul_right,
      inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h₃ : 1 + 2 * ⟪-b, translation b x⟫ + ‖-b‖ ^ 2 * ‖translation b x‖ ^ 2 =
      (1 - ‖b‖ ^ 2) ^ 2 / (1 + 2 * ⟪b, x⟫ + ‖b‖ ^ 2 * ‖x‖ ^ 2) := by
    rw [h₁, h₂, norm_neg]
    field_simp
    ring
  rw [translation, PoincareBall.moebiusTranslation, h₃, h₁, h₂, norm_neg, translation,
    PoincareBall.moebiusTranslation]
  match_scalars <;> field_simp
  ring

/-- A translation by a point of the ball is an isometry of the Poincaré ball. -/
theorem exists_isometry (hb : ‖b‖ < 1) : ∃ f ∈ PoincareBall.isometryGroup (EuclideanSpace ℝ (Fin n)),
    ∀ x, (f x : EuclideanSpace ℝ (Fin n)) = translation b x := by
  have key (b : EuclideanSpace ℝ (Fin n)) (hb : ‖b‖ < 1) (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
      translation b x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    have hx := mem_ball_zero_iff.mp x.2
    have h := one_sub_norm_sq hb hx.le
    have : 0 < 1 - ‖translation b x‖ ^ 2 := by
      rw [h]
      have := denom_pos hb hx.le
      have : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
      have : 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
      positivity
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (translation b x)]
  have hx (x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := (mem_ball_zero_iff.mp x.2).le
  refine ⟨⟨fun x => ⟨translation b x, key b hb x⟩,
    fun x => ⟨translation (-b) x, key (-b) (by rwa [norm_neg]) x⟩,
    fun x => Subtype.ext (translation_neg hb (hx x)), fun x => Subtype.ext ?_⟩, fun u v => ?_, fun _ => rfl⟩
  · have := translation_neg (b := -b) (by rwa [norm_neg]) (hx x)
    rwa [neg_neg] at this
  · have h₁ := (denom_pos hb (hx u)).ne'
    have h₂ := (denom_pos hb (hx v)).ne'
    have h₃ {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) : 1 - ‖x‖ ^ 2 ≠ 0 := by
      nlinarith [norm_nonneg x]
    have h₄ := h₃ hb
    have h₅ := h₃ (mem_ball_zero_iff.mp u.2)
    have h₆ := h₃ (mem_ball_zero_iff.mp v.2)
    refine congrArg (fun r => Real.arcosh (1 + r)) ?_
    change 2 * ‖translation b u - translation b v‖ ^ 2 /
      ((1 - ‖translation b u‖ ^ 2) * (1 - ‖translation b v‖ ^ 2)) = _
    rw [norm_sub_sq hb (hx u) (hx v), one_sub_norm_sq hb (hx u), one_sub_norm_sq hb (hx v)]
    field_simp

/-- On the diameter through `b`, points are added like velocities in the theory of relativity. -/
theorem translation_smul {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {s t : ℝ} (h : 1 + s * t ≠ 0) :
    translation (s • e) (t • e) = ((s + t) / (1 + s * t)) • e := by
  have h₁ : ⟪s • e, t • e⟫ = s * t := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have h₂ (r : ℝ) : ‖r • e‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have h₃ : 1 + 2 * (s * t) + s ^ 2 * t ^ 2 = (1 + s * t) ^ 2 := by ring
  rw [translation, PoincareBall.moebiusTranslation, h₁, h₂, h₂, h₃]
  match_scalars
  field_simp
  ring

/-- The translation of the plane by half a unit to the right, at a point above the centre. -/
theorem translation_example : translation !₂[1 / 2, 0] !₂[0, 1 / 2] = !₂[10 / 17, 6 / 17] := by
  ext i
  fin_cases i <;> simp [translation, PoincareBall.moebiusTranslation, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Fin.sum_univ_two] <;> norm_num

end Published2.BallTranslation.Sanity
