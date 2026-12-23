import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Diagonals slid towards the two axes

The two diagonals of the punctured torus through `(1, -1)` are isotopic to the curves on which the
product of the tangents of the half angles is `±(1 - u)² / (1 + u)²`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-- The angle `x` moved by the circle automorphism with parameter `u`. -/
def slide (u x : ℝ) : ℝ := x - 2 * arctan (u * sin x / (1 + u * cos x))

lemma one_add_mul_cos_pos {u : ℝ} (hu : |u| < 1) (x : ℝ) : 0 < 1 + u * cos x := by
  have h : |u * cos x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans_lt hu
  linarith [(abs_lt.1 h).1]

lemma slide_denom_pos {u : ℝ} (hu : |u| < 1) (x : ℝ) : 0 < 1 + 2 * u * cos x + u ^ 2 := by
  nlinarith [pow_pos (one_add_mul_cos_pos hu x) 2, sq_nonneg (u * sin x), sin_sq_add_cos_sq x,
    mul_self_nonneg u]

lemma one_add_sq_slide {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    1 + (u * sin x / (1 + u * cos x)) ^ 2 =
      (1 + 2 * u * cos x + u ^ 2) / (1 + u * cos x) ^ 2 := by
  have h := (one_add_mul_cos_pos hu x).ne'
  field_simp
  linear_combination u ^ 2 * sin_sq_add_cos_sq x

lemma cos_two_arctan (k : ℝ) : cos (2 * arctan k) = 2 / (1 + k ^ 2) - 1 := by
  rw [cos_two_mul, cos_sq_arctan]
  ring

lemma sin_two_arctan (k : ℝ) : sin (2 * arctan k) = 2 * k / (1 + k ^ 2) := by
  rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm,
    mul_self_sqrt (by positivity), mul_one, mul_div_assoc]

lemma cos_two_arctan_slide {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    cos (2 * arctan (u * sin x / (1 + u * cos x))) =
      (2 * (1 + u * cos x) ^ 2 - (1 + 2 * u * cos x + u ^ 2)) / (1 + 2 * u * cos x + u ^ 2) := by
  rw [cos_two_arctan, one_add_sq_slide hu, div_div_eq_mul_div, sub_div,
    div_self (slide_denom_pos hu x).ne']

lemma sin_two_arctan_slide {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    sin (2 * arctan (u * sin x / (1 + u * cos x))) =
      2 * (u * sin x) * (1 + u * cos x) / (1 + 2 * u * cos x + u ^ 2) := by
  rw [sin_two_arctan, one_add_sq_slide hu, div_div_eq_mul_div]
  congr 1
  have h := (one_add_mul_cos_pos hu x).ne'
  field_simp

/-- The cosine of a slid angle. -/
lemma cos_slide {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    cos (slide u x) = (cos x * (1 + u ^ 2) + 2 * u) / (1 + 2 * u * cos x + u ^ 2) := by
  rw [slide, cos_sub, cos_two_arctan_slide hu, sin_two_arctan_slide hu, mul_div_assoc',
    mul_div_assoc', ← add_div]
  congr 1
  linear_combination (2 * u + 2 * u ^ 2 * cos x) * sin_sq_add_cos_sq x

/-- The sine of a slid angle. -/
lemma sin_slide {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    sin (slide u x) = sin x * (1 - u ^ 2) / (1 + 2 * u * cos x + u ^ 2) := by
  rw [slide, sin_sub, cos_two_arctan_slide hu, sin_two_arctan_slide hu, mul_div_assoc',
    mul_div_assoc', ← sub_div]
  congr 1
  ring

lemma slide_add_two_pi (u x : ℝ) : slide u (x + 2 * π) = slide u x + 2 * π := by
  simp only [slide, sin_add_two_pi, cos_add_two_pi]
  ring

lemma slide_sub_two_pi (u x : ℝ) : slide u (x - 2 * π) = slide u x - 2 * π := by
  simp only [slide, sin_sub_two_pi, cos_sub_two_pi]
  ring

lemma slide_zero (x : ℝ) : slide 0 x = x := by simp [slide]

lemma contDiff_slide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u x : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (hx : ContDiff ℝ ∞ x) (h : ∀ p, |u p| < 1) :
    ContDiff ℝ ∞ fun p => slide (u p) (x p) :=
  hx.sub (contDiff_const.mul (contDiff_arctan.comp ((hu.mul (contDiff_sin.comp hx)).div
    (contDiff_const.add (hu.mul (contDiff_cos.comp hx)))
    fun p => (one_add_mul_cos_pos (h p) (x p)).ne')))

/-- A slid angle grows with positive speed. -/
lemma hasDerivAt_slide {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    HasDerivAt (slide u) ((1 - u ^ 2) / (1 + 2 * u * cos x + u ^ 2)) x := by
  have hne := (one_add_mul_cos_pos hu x).ne'
  have h' := (slide_denom_pos hu x).ne'
  have hk : HasDerivAt (fun y => u * sin y / (1 + u * cos y)) _ x :=
    ((hasDerivAt_sin x).const_mul u).div (((hasDerivAt_cos x).const_mul u).const_add 1) hne
  refine ((hasDerivAt_id x).sub (hk.arctan.const_mul 2)).congr_deriv ?_
  rw [one_add_sq_slide hu]
  field_simp
  linear_combination (-2 * u ^ 2) * sin_sq_add_cos_sq x

/-- The diagonal of slope `e` through `(0, π)` in angles, slid by `u`. -/
def slidDiagonal (e u t : ℝ) : ℝ × ℝ :=
  (slide u (2 * π * t), slide u (π + e * (2 * π * t)))

lemma slidDiagonal_mem_punctured {e u : ℝ} (he : e = 1 ∨ e = -1) (hu : |u| < 1) (t : ℝ) :
    angleMap 1 (slidDiagonal e u t) ∈ punctured := by
  refine angleMap_mem_punctured fun m n hm hn => ?_
  have c : ∀ k : ℤ, cos (π + k * (2 * π)) = -1 := fun k => by
    rw [cos_add_int_mul_two_pi, cos_pi]
  have h1 : cos (slide u (2 * π * t)) = -1 := by
    rw [show slide u (2 * π * t) = π + m * (2 * π) from hm, c]
  have h2 : cos (slide u (π + e * (2 * π * t))) = -1 := by
    rw [show slide u (π + e * (2 * π * t)) = π + n * (2 * π) from hn, c]
  rw [cos_slide hu, div_eq_iff (slide_denom_pos hu _).ne', cos_add, cos_pi, sin_pi] at h2
  rw [cos_slide hu, div_eq_iff (slide_denom_pos hu _).ne'] at h1
  have hce : cos (e * (2 * π * t)) = cos (2 * π * t) := by
    rcases he with rfl | rfl <;> simp
  rw [hce] at h2
  rw [abs_lt] at hu
  have hmul : (cos (2 * π * t) + 1) * (1 + u) ^ 2 = 0 := by linear_combination h1
  have hmul' : (1 - cos (2 * π * t)) * (1 + u) ^ 2 = 0 := by linear_combination h2
  have hpos : (1 + u) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  linarith [(mul_eq_zero.1 hmul).resolve_right hpos, (mul_eq_zero.1 hmul').resolve_right hpos]

lemma contDiff_slidDiagonal (e : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u x : E → ℝ} (hu : ContDiff ℝ ∞ u) (hx : ContDiff ℝ ∞ x) (h : ∀ p, |u p| < 1) :
    ContDiff ℝ ∞ fun p => slidDiagonal e (u p) (x p) :=
  (contDiff_slide hu (contDiff_const.mul hx) h).prodMk
    (contDiff_slide hu (contDiff_const.add (contDiff_const.mul (contDiff_const.mul hx))) h)

lemma isAngleLink_slidDiagonal {e u : ℝ} (he : e = 1 ∨ e = -1) (hu : |u| < 1) :
    IsAngleLink (n := 1) (fun _ => slidDiagonal e u) fun _ _ => 1 / 2 := by
  have hs : ContDiff ℝ ∞ (slidDiagonal e u) :=
    contDiff_slidDiagonal e contDiff_const contDiff_id fun _ => hu
  refine ⟨fun _ => hs, fun _ => contDiff_const, fun _ _ => by norm_num, fun _ t => ?_,
    fun _ _ => rfl, fun i j s t hst _ => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · refine angleMap_one_eq_iff.2 ⟨⟨1, ?_⟩, ?_⟩
    · simp [slidDiagonal, mul_add, slide_add_two_pi]
    · rcases he with rfl | rfl
      · exact ⟨1, by simp [slidDiagonal, mul_add, ← add_assoc, slide_add_two_pi]⟩
      · refine ⟨-1, ?_⟩
        simp only [slidDiagonal]
        rw [show π + -1 * (2 * π * (t + 1)) = π + -1 * (2 * π * t) - 2 * π by ring,
          slide_sub_two_pi]
        push_cast
        ring
  · obtain ⟨⟨m, hm⟩, -⟩ := angleMap_one_eq_iff.1 hst
    simp only [slidDiagonal] at hm
    have hc := congrArg cos hm
    have hS := congrArg sin hm
    rw [cos_add_int_mul_two_pi, cos_slide hu, cos_slide hu,
      div_eq_div_iff (slide_denom_pos hu _).ne' (slide_denom_pos hu _).ne'] at hc
    rw [sin_add_int_mul_two_pi, sin_slide hu, sin_slide hu] at hS
    have hu2 : (1 - u ^ 2) ≠ 0 := by
      have := (sq_lt_one_iff_abs_lt_one u).2 hu
      linarith
    have hC : cos (2 * π * s) = cos (2 * π * t) :=
      sub_eq_zero.1 ((mul_eq_zero.1 (show (cos (2 * π * s) - cos (2 * π * t)) * (1 - u ^ 2) ^ 2 = 0
        by linear_combination hc)).resolve_right (pow_ne_zero 2 hu2))
    rw [hC, div_left_inj' (slide_denom_pos hu _).ne'] at hS
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hC.symm (mul_right_cancel₀ hu2 hS).symm)
    exact ⟨k, by nlinarith [Real.pi_pos, hk]⟩
  · intro h0
    have h1 : HasDerivAt (fun x : ℝ => slide u (2 * π * x))
        ((1 - u ^ 2) / (1 + 2 * u * cos (2 * π * t) + u ^ 2) * (2 * π)) t := by
      have hl : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      exact (hasDerivAt_slide hu (2 * π * t)).comp t hl
    have h2 := ((hs.differentiable (by simp) t).hasDerivAt).fst
    rw [h0] at h2
    have := h1.unique h2
    have hu2 : 0 < 1 - u ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one u).2 hu
      linarith
    have hpos : 0 < (1 - u ^ 2) / (1 + 2 * u * cos (2 * π * t) + u ^ 2) * (2 * π) :=
      mul_pos (div_pos hu2 (slide_denom_pos hu _)) two_pi_pos
    simp at this
    rcases this with h | h
    · linarith
    · exact (slide_denom_pos hu _).ne' h

/-- A diagonal of slope `e` is isotopic to each of its slid versions. -/
lemma isIsotopic_slidDiagonal (e : ℤ) {d : ℝ} (hd : d = e) (he : d = 1 ∨ d = -1) {u : ℝ}
    (hu : |u| < 1) :
    (restrictToPunctured (curve (1, Circle.exp π) 1 e isCoprime_one_left)
        (diagonalCurve_ne_puncture (hd ▸ he))).flatLift.IsIsotopic
      (puncturedLink 1 one_ne_zero (isAngleLink_slidDiagonal he hu)
        fun _ t => slidDiagonal_mem_punctured he hu t) := by
  subst hd
  have hb : ∀ p : ℝ, |u * sin (π / 2 * p)| < 1 := fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans_lt hu
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => slidDiagonal e (u * sin (π / 2 * p.1)) p.2 :=
    contDiff_slidDiagonal (e : ℝ) (u := fun p : ℝ × ℝ => u * sin (π / 2 * p.1)) (x := Prod.snd)
      (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_fst))) contDiff_snd
      fun p => hb p.1
  have hl : ∀ v : ℝ, IsAngleLink (n := 1) (fun _ t => slidDiagonal e (u * sin (π / 2 * v)) t)
      fun _ _ => 1 / 2 := fun v => isAngleLink_slidDiagonal he (hb v)
  refine isIsotopic_of_family (fun _ => 1) (fun _ p => slidDiagonal e (u * sin (π / 2 * p.1)) p.2)
    (fun _ _ => 1 / 2) contDiff_const (fun _ => hW) (fun _ => contDiff_const)
    (fun _ _ => one_ne_zero) (fun v _ => hl v)
    (fun v _ _ t => slidDiagonal_mem_punctured he (hb v) t) ?_ ?_
  · rw [image_support_flatLift, show ((1, Circle.exp π) : Torus) = angleMap 1 ((0, π) : ℝ × ℝ) by
      simp [angleMap], flatLift_curve_angleMap, support_angleLink, support_angleLink]
    refine iUnion_congr fun _ => congrArg range (funext fun t => framedPoint_congr ?_)
    simp only [slidDiagonal, mul_zero, sin_zero, slide_zero]
    congr 1
    simp
    constructor <;> ring
  · rw [image_support_puncturedLink, support_angleLink, support_angleLink]
    simp

end Canon.Skein.Torus

end
