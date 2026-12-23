import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Functions for the models of two crossing graphs

The rounded absolute value, the width of a scaled smoothing, and a strictly increasing function
that passes from the translation by `-1` to the translation by `1`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.MarkedSurface

/-- The absolute value, rounded inside `[-1/2, 1/2]`: zero at zero and strictly increasing
afterwards. -/
def roundedAbs (x : ℝ) : ℝ := x * (2 * Real.smoothTransition (x + 1 / 2) - 1)

@[simp] lemma roundedAbs_zero : roundedAbs 0 = 0 := by simp [roundedAbs]

lemma roundedAbs_neg (x : ℝ) : roundedAbs (-x) = roundedAbs x := by
  rw [roundedAbs, roundedAbs, show -x + 1 / 2 = 1 - (x + 1 / 2) by ring, smoothTransition_one_sub]
  ring

lemma contDiff_roundedAbs : ContDiff ℝ ∞ roundedAbs :=
  contDiff_id.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sub
    contDiff_const)

lemma roundedAbs_of_half_le {x : ℝ} (h : 1 / 2 ≤ x) : roundedAbs x = x := by
  rw [roundedAbs, Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma roundedAbs_of_half_le_abs {x : ℝ} (h : 1 / 2 ≤ |x|) : roundedAbs x = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢; exact roundedAbs_of_half_le h
  · rw [abs_of_neg hx] at h ⊢
    rw [← roundedAbs_neg]; exact roundedAbs_of_half_le h

/-- The sign part of the rounded absolute value is positive on positive numbers. -/
lemma half_lt_smoothTransition {x : ℝ} (h : 0 < x) : 1 / 2 < Real.smoothTransition (x + 1 / 2) := by
  have hden := Real.smoothTransition.pos_denom (x + 1 / 2)
  rw [Real.smoothTransition, lt_div_iff₀ hden, show 1 - (x + 1 / 2) = 1 / 2 - x by ring] at *
  suffices expNegInvGlue (1 / 2 - x) < expNegInvGlue (x + 1 / 2) by linarith
  rcases le_or_gt (1 / 2 - x) 0 with h' | h'
  · rw [expNegInvGlue.zero_of_nonpos h']; exact expNegInvGlue.pos_of_pos (by linarith)
  · rw [expNegInvGlue, expNegInvGlue, if_neg h'.not_ge, if_neg (by linarith), Real.exp_lt_exp,
      neg_lt_neg_iff, inv_lt_inv₀ (by linarith) h']
    linarith

lemma roundedAbs_pos {x : ℝ} (h : 0 < x) : 0 < roundedAbs x :=
  mul_pos h (by linarith [half_lt_smoothTransition h])

lemma strictMonoOn_roundedAbs : StrictMonoOn roundedAbs (Ici 0) := fun x hx y hy hxy => by
  rcases (mem_Ici.1 hx).eq_or_lt with rfl | h
  · rw [roundedAbs_zero]; exact roundedAbs_pos hxy
  · have := Real.smoothTransition.monotone (show x + 1 / 2 ≤ y + 1 / 2 by linarith)
    have := half_lt_smoothTransition h
    rw [roundedAbs, roundedAbs]
    nlinarith

lemma roundedAbs_abs (x : ℝ) : roundedAbs |x| = roundedAbs x := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, roundedAbs_neg]

lemma roundedAbs_nonneg (x : ℝ) : 0 ≤ roundedAbs x := by
  rw [← roundedAbs_abs]
  rcases (abs_nonneg x).eq_or_lt with h | h
  · rw [← h, roundedAbs_zero]
  · exact (roundedAbs_pos h).le

lemma roundedAbs_lt_one_iff {x : ℝ} : roundedAbs x < 1 ↔ |x| < 1 := by
  rw [← roundedAbs_abs, ← strictMonoOn_roundedAbs.lt_iff_lt (mem_Ici.2 (abs_nonneg x))
    (mem_Ici.2 zero_le_one), roundedAbs_of_half_le (show (1 / 2 : ℝ) ≤ 1 by norm_num)]

lemma roundedAbs_eq_one_iff {x : ℝ} : roundedAbs x = 1 ↔ |x| = 1 := by
  rw [← roundedAbs_abs, ← strictMonoOn_roundedAbs.injOn.eq_iff (mem_Ici.2 (abs_nonneg x))
    (mem_Ici.2 zero_le_one), roundedAbs_of_half_le (show (1 / 2 : ℝ) ≤ 1 by norm_num)]

lemma roundedAbs_le_abs (x : ℝ) : roundedAbs x ≤ |x| := by
  rw [← roundedAbs_abs, roundedAbs]
  nlinarith [abs_nonneg x, Real.smoothTransition.le_one (|x| + 1 / 2)]

/-- The width of the smoothing of a crossing, scaled by `1/8`. -/
def bendWidth (w : ℝ) : ℝ := Skein.smoothingWidth (8 * w) / 8

lemma contDiff_bendWidth : ContDiff ℝ ∞ bendWidth :=
  (Skein.contDiff_smoothingWidth.comp (contDiff_const.mul contDiff_id)).div_const 8

lemma bendWidth_pos (w : ℝ) : 0 < bendWidth w := by
  have := Skein.smoothingWidth_pos (8 * w)
  unfold bendWidth; positivity

lemma bendWidth_of_le_abs {w : ℝ} (h : 1 / 16 ≤ |w|) : bendWidth w = |w| := by
  rw [bendWidth, Skein.smoothingWidth_of_half_le_abs (by rw [abs_mul]; norm_num; linarith),
    abs_mul]
  norm_num

lemma bendWidth_neg (w : ℝ) : bendWidth (-w) = bendWidth w := by
  rw [bendWidth, bendWidth, Skein.smoothingWidth, Skein.smoothingWidth]
  ring_nf

lemma abs_le_bendWidth (w : ℝ) : |w| ≤ bendWidth w := by
  rw [bendWidth, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  calc |w| * 8 = |8 * w| := by rw [abs_mul]; norm_num; ring
    _ ≤ Skein.smoothingWidth (8 * w) :=
      Real.abs_le_sqrt (by linarith [Skein.bend_nonneg ((8 * w) ^ 2)])

lemma bendWidth_le (w : ℝ) : bendWidth w ≤ |w| + 1 / 16 := by
  rw [bendWidth, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  rw [Skein.smoothingWidth, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Skein.bend_le ((8 * w) ^ 2), sq_abs w, abs_nonneg w]

/-- The rounded absolute value, scaled by `1/8`. -/
def bendCap (w : ℝ) : ℝ := roundedAbs (8 * w) / 8

lemma contDiff_bendCap : ContDiff ℝ ∞ bendCap :=
  (contDiff_roundedAbs.comp (contDiff_const.mul contDiff_id)).div_const 8

lemma bendCap_of_le_abs {w : ℝ} (h : 1 / 16 ≤ |w|) : bendCap w = |w| := by
  rw [bendCap, roundedAbs_of_half_le_abs (by rw [abs_mul]; norm_num; linarith), abs_mul]
  norm_num

lemma bendCap_le_abs (w : ℝ) : bendCap w ≤ |w| := by
  rw [bendCap, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  exact (roundedAbs_le_abs _).trans_eq (by rw [abs_mul]; norm_num; ring)

lemma bendCap_neg (w : ℝ) : bendCap (-w) = bendCap w := by
  rw [bendCap, bendCap, mul_neg, roundedAbs_neg]

@[simp] lemma bendCap_zero : bendCap 0 = 0 := by simp [bendCap]

/-- An increasing function that is `r - 1` up to one and `r + 1` from two on. -/
def passage (r : ℝ) : ℝ := r - 1 + 2 * Real.smoothTransition (r - 1)

lemma contDiff_passage : ContDiff ℝ ∞ passage :=
  (contDiff_id.sub contDiff_const).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma passage_of_le_one {r : ℝ} (h : r ≤ 1) : passage r = r - 1 := by
  rw [passage, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma passage_of_two_le {r : ℝ} (h : 2 ≤ r) : passage r = r + 1 := by
  rw [passage, Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma strictMono_passage : StrictMono passage := fun x y hxy => by
  have := Real.smoothTransition.monotone (show x - 1 ≤ y - 1 by linarith)
  unfold passage; linarith

lemma deriv_passage_pos (r : ℝ) : 0 < deriv passage r := by
  have hd : HasDerivAt passage (1 + 2 * deriv Real.smoothTransition (r - 1)) r := by
    refine ((hasDerivAt_id r).sub_const 1).add (HasDerivAt.const_mul 2 ?_)
    exact (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      (r - 1)).hasDerivAt).comp_sub_const r 1
  rw [hd.deriv]
  linarith [Real.smoothTransition.monotone.deriv_nonneg (x := r - 1)]

lemma surjective_passage : Function.Surjective passage := fun y => by
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show y - 1 ≤ y + 1 by linarith)
    contDiff_passage.continuous.continuousOn
    (show y ∈ Icc (passage (y - 1)) (passage (y + 1)) by
      constructor <;> simp only [passage] <;>
        linarith [Real.smoothTransition.nonneg (y + 1 - 1), Real.smoothTransition.le_one (y - 1 -
            1)])
  exact ⟨x, hx⟩

/-- The inverse of the passage. -/
def passageInv : ℝ → ℝ :=
  ((strictMono_passage.orderIsoOfSurjective passage surjective_passage).toHomeomorph).symm

lemma passage_passageInv (y : ℝ) : passage (passageInv y) = y :=
  ((strictMono_passage.orderIsoOfSurjective passage
      surjective_passage).toHomeomorph).apply_symm_apply y

lemma passageInv_passage (r : ℝ) : passageInv (passage r) = r :=
  strictMono_passage.injective (passage_passageInv _)

lemma strictMono_passageInv : StrictMono passageInv := fun x y h =>
  strictMono_passage.lt_iff_lt.1 (by rwa [passage_passageInv, passage_passageInv])

lemma contDiff_passageInv : ContDiff ℝ ∞ passageInv :=
  ((strictMono_passage.orderIsoOfSurjective passage
      surjective_passage).toHomeomorph).contDiff_symm_deriv
    (fun r => (deriv_passage_pos r).ne')
    (fun r => (contDiff_passage.differentiable (by simp) r).hasDerivAt) contDiff_passage

lemma passageInv_of_le_zero {x : ℝ} (h : x ≤ 0) : passageInv x = x + 1 := by
  rw [← passageInv_passage (x + 1), passage_of_le_one (by linarith), add_sub_cancel_right]

lemma passageInv_of_three_le {x : ℝ} (h : 3 ≤ x) : passageInv x = x - 1 := by
  rw [← passageInv_passage (x - 1), passage_of_two_le (by linarith), sub_add_cancel]

end Canon.MarkedSurface

end
