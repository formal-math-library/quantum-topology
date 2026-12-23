/-
The motion of the plane that shrinks a unit disc inside the foot of a handle.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Shrinking a disc inside the foot of a handle

A radial motion of the plane with compact support, the identity on the disc of radius `1/4`, at
the end of which the unit disc is the disc of squared radius `3/32`.  It commutes with the
reflection by which glued discs correspond.

## Main definitions

* `BordismPresentation.ModularFunctor.shrink`: the motion.
-/

open scoped unitInterval
open Set Metric Function

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The amount of shrinking at the radius `r`. -/
def shrinkBump (r : ℝ) : ℝ :=
  max 0 (min (4 / 3 * (r - 1 / 4)) (2 - r))

/-- The shrinking of the unit circle. -/
def shrinkRate : ℝ :=
  1 - √(3 / 32)

/-- The rate is nonnegative and less than `3/4`. -/
theorem shrinkRate_mem : shrinkRate ∈ Icc (0 : ℝ) (7 / 10) := by
  have h1 : √(3 / 32) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have h2 : (3 / 10 : ℝ) ≤ √(3 / 32) := Real.le_sqrt_of_sq_le (by norm_num)
  constructor <;> simp only [shrinkRate] <;> linarith

/-- The radius to which the radius `r` is carried at time `t`. -/
def shrinkRadius (t r : ℝ) : ℝ :=
  r - t * shrinkRate * shrinkBump r

/-- The radii are continuous. -/
theorem continuous_shrinkRadius (t : ℝ) : Continuous (shrinkRadius t) := by
  unfold shrinkRadius shrinkBump
  fun_prop

/-- Up to the radius `1/4` nothing shrinks. -/
theorem shrinkBump_of_le {r : ℝ} (h : r ≤ 1 / 4) : shrinkBump r = 0 :=
  max_eq_left ((min_le_left _ _).trans (by linarith))

/-- From the radius `2` nothing shrinks. -/
theorem shrinkBump_of_ge {r : ℝ} (h : 2 ≤ r) : shrinkBump r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The radii are strictly increasing in the radius. -/
theorem strictMono_shrinkRadius {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono (shrinkRadius t) := by
  intro r r' hr
  have hb : shrinkBump r' - shrinkBump r ≤ 4 / 3 * (r' - r) := by
    simp only [shrinkBump, max_def, min_def]
    split_ifs <;> linarith
  obtain ⟨h1, h2⟩ := shrinkRate_mem
  have h3 : t * shrinkRate ∈ Icc (0 : ℝ) (7 / 10) :=
    ⟨mul_nonneg ht.1 h1, (mul_le_of_le_one_left h1 ht.2).trans h2⟩
  have h4 : t * shrinkRate * (shrinkBump r' - shrinkBump r) ≤ 14 / 15 * (r' - r) := by
    rcases le_total (shrinkBump r' - shrinkBump r) 0 with h | h
    · nlinarith [h3.1, h3.2]
    · nlinarith [h3.1, h3.2]
  simp only [shrinkRadius]
  nlinarith

/-- The motion of the plane that shrinks the unit disc. -/
def shrink (t : I) (z : ℂ) : ℂ :=
  (1 - (t : ℝ) * shrinkRate * (shrinkBump ‖z‖ / max ‖z‖ (1 / 4))) • z

/-- The radius after shrinking. -/
theorem norm_shrink (t : I) (z : ℂ) : ‖shrink t z‖ = shrinkRadius t ‖z‖ := by
  have h0 : 0 ≤ shrinkRadius t ‖z‖ := by
    have h := (strictMono_shrinkRadius t.2).monotone (norm_nonneg z)
    rwa [show shrinkRadius t 0 = 0 by simp [shrinkRadius, shrinkBump_of_le]] at h
  rw [shrink, norm_smul, Real.norm_eq_abs]
  rcases le_or_gt ‖z‖ (1 / 4) with h | h
  · simp [shrinkRadius, shrinkBump_of_le h]
  · have hz : 0 < ‖z‖ := by linarith
    have hfac : 1 - (t : ℝ) * shrinkRate * (shrinkBump ‖z‖ / max ‖z‖ (1 / 4)) =
        shrinkRadius t ‖z‖ / ‖z‖ := by
      rw [max_eq_left h.le, shrinkRadius]
      field_simp
    rw [hfac, abs_of_nonneg (div_nonneg h0 hz.le), div_mul_cancel₀ _ hz.ne']

/-- The factor of the shrinking is positive. -/
theorem shrink_factor_pos (t : I) (z : ℂ) :
    0 < 1 - (t : ℝ) * shrinkRate * (shrinkBump ‖z‖ / max ‖z‖ (1 / 4)) := by
  rcases le_or_gt ‖z‖ (1 / 4) with h | h
  · simp [shrinkBump_of_le h]
  · have hz : 0 < ‖z‖ := by linarith
    have h1 := strictMono_shrinkRadius t.2 hz
    rw [show shrinkRadius t 0 = 0 by simp [shrinkRadius, shrinkBump_of_le]] at h1
    rw [max_eq_left h.le]
    have h2 : 1 - (t : ℝ) * shrinkRate * (shrinkBump ‖z‖ / ‖z‖) = shrinkRadius t ‖z‖ / ‖z‖ := by
      rw [shrinkRadius]
      field_simp
    rw [h2]
    positivity

/-- Up to the radius `1/4` nothing moves. -/
theorem shrink_of_le (t : I) {z : ℂ} (h : ‖z‖ ≤ 1 / 4) : shrink t z = z := by
  simp [shrink, shrinkBump_of_le h]

/-- The shrinking is a motion of the plane with compact support. -/
theorem isPlaneMotion_shrink : Canon.IsPlaneMotion univ shrink := by
  refine ⟨?_, fun t => ⟨fun z w h => ?_, fun y => ?_⟩, fun z => ?_, closedBall 0 2,
    isCompact_closedBall _ _, subset_univ _, fun t z hz => ?_⟩
  · have hd : ∀ p : I × ℂ, max ‖p.2‖ (1 / 4) ≠ 0 := fun p =>
      (lt_max_of_lt_right (by norm_num)).ne'
    have hb : Continuous fun p : I × ℂ => shrinkBump ‖p.2‖ := by
      unfold shrinkBump
      fun_prop
    exact (continuous_const.sub (((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).mul (hb.div (continuous_snd.norm.max continuous_const) hd))).smul
        continuous_snd
  · have hn := congrArg norm h
    rw [norm_shrink, norm_shrink] at hn
    have he := (strictMono_shrinkRadius t.2).injective hn
    simp only [shrink, he] at h
    exact smul_right_injective ℂ (he ▸ shrink_factor_pos t z).ne' h
  · obtain ⟨r, hr, hry⟩ : ∃ r ∈ Icc 0 (max ‖y‖ 2), shrinkRadius t r = ‖y‖ := by
      have h1 : shrinkRadius t 0 = 0 := by simp [shrinkRadius, shrinkBump_of_le]
      have h2 : ‖y‖ ≤ shrinkRadius t (max ‖y‖ 2) := by
        rw [shrinkRadius, shrinkBump_of_ge (le_max_right _ _), mul_zero, sub_zero]
        exact le_max_left _ _
      exact intermediate_value_Icc (le_trans (by norm_num) (le_max_right _ _))
        (continuous_shrinkRadius t).continuousOn ⟨h1.le.trans (norm_nonneg y), h2⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, shrink_of_le t (by norm_num)⟩
    · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hr0 : 0 < r := hr.1.lt_of_ne fun h => by
        rw [← h, show shrinkRadius t 0 = 0 by simp [shrinkRadius, shrinkBump_of_le]] at hry
        linarith
      have hn : ‖(r / ‖y‖) • y‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr0 hy'), div_mul_cancel₀ _ hy'.ne']
      refine ⟨(r / ‖y‖) • y, ?_⟩
      have hc : 1 - (t : ℝ) * shrinkRate * (shrinkBump r / max r (1 / 4)) = ‖y‖ / r := by
        rcases le_or_gt r (1 / 4) with h | h
        · have : shrinkRadius t r = r := by simp [shrinkRadius, shrinkBump_of_le h]
          rw [← hry, this, div_self hr0.ne']
          simp [shrinkBump_of_le h]
        · rw [← hry, max_eq_left h.le, shrinkRadius]
          field_simp
      rw [shrink, hn, hc, smul_smul, div_mul_div_cancel₀ hr0.ne', div_self hy'.ne', one_smul]
  · simp [shrink]
  · simp [shrink, shrinkBump_of_ge (not_le.1 (by simpa using hz)).le]

/-- At the end exactly the unit disc lies in the disc of squared radius `3/32`. -/
theorem norm_shrink_one_sq_le_iff (z : ℂ) : ‖shrink 1 z‖ ^ 2 ≤ 3 / 32 ↔ ‖z‖ ≤ 1 := by
  have h1 : shrinkRadius 1 1 = √(3 / 32) := by
    norm_num [shrinkRadius, shrinkBump, shrinkRate]
  rw [← Real.le_sqrt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 32), norm_shrink, ← h1]
  exact (strictMono_shrinkRadius (show (1 : ℝ) ∈ Icc 0 1 by simp)).le_iff_le

/-- At the end exactly the open unit disc lies inside the glued discs. -/
theorem norm_shrink_one_sq_lt_iff (z : ℂ) : ‖shrink 1 z‖ ^ 2 < 3 / 32 ↔ ‖z‖ < 1 := by
  have h1 : shrinkRadius 1 1 = √(3 / 32) := by
    norm_num [shrinkRadius, shrinkBump, shrinkRate]
  rw [← Real.lt_sqrt (norm_nonneg _), norm_shrink, ← h1]
  exact (strictMono_shrinkRadius (show (1 : ℝ) ∈ Icc 0 1 by simp)).lt_iff_lt

/-- The shrinking commutes with the reflection of glued discs. -/
theorem shrink_seamReflection (t : I) (z : ℂ) :
    shrink t (seamReflection z) = seamReflection (shrink t z) := by
  simp [shrink, seamReflection, Complex.real_smul]

end BordismPresentation.ModularFunctor

end
