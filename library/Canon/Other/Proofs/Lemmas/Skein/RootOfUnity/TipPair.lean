import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.TubeLinks
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two sides of a strand through the core of a tube

The tip over the core runs straight along the real axis of the disc over the point `1` of the core,
framed by one turn along the core, and is bent to the height `σ / 2` in the middle.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.SolidTorus

/-- The height of a bent tip: one half over the middle, zero from distance one half on. -/
def tipHeight (ξ : ℝ) : ℝ := Real.smoothTransition (3 * (1 - 4 * ξ ^ 2)) / 2

lemma contDiff_tipHeight : ContDiff ℝ ∞ tipHeight :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))))).div_const 2

lemma tipHeight_mem_Icc (ξ : ℝ) : tipHeight ξ ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨div_nonneg (Real.smoothTransition.nonneg _) zero_le_two,
    div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) zero_le_two⟩

lemma tipHeight_zero : tipHeight 0 = 1 / 2 := by
  rw [tipHeight, Real.smoothTransition.one_of_one_le (by norm_num)]

lemma tipHeight_eq_zero {ξ : ℝ} (h : 1 / 2 ≤ |ξ|) : tipHeight ξ = 0 := by
  rw [tipHeight, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs ξ, abs_nonneg ξ]),
    zero_div]

/-- The tip at the side `σ`, in the coordinates of the tube. -/
def tipBand (σ ξ : ℝ) : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
  coverPoint (0, ξ + (σ * tipHeight ξ : ℝ) * Complex.I) (2 * Real.pi, 0)

end Canon.SolidTorus

end
