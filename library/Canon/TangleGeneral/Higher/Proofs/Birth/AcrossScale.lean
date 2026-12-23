import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The scales of the contraction across the axis

At times given at the vertices the contraction across the axis has at each parameter the scale
`1 - χ`, with `χ` the smooth step of the affine interpolation of the times. So it falls from `1` to
`0` as the times rise from `0` to `1`, smoothly in the parameter, and commutes with the maps of
vertices as a function of all vectors.

## Main definitions

* `TangleGeneral.Higher.acrossScale w`: the scales.

## Main results

* `TangleGeneral.Higher.acrossScale_pushforward`: naturality.
* `TangleGeneral.Higher.acrossScale_zero`, `acrossScale_one`: the two ends.
-/

open Set HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l m : ℕ}

/-- The scales of the contraction at the times `w`. -/
def acrossScale (w : Fin (l + 1) → ℝ) (v : Fin (l + 1) → ℝ) : ℝ :=
  1 - Real.smoothTransition (∑ i, v i * w i)

/-- They are smooth. -/
theorem contDiff_acrossScale (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (acrossScale w) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ ℝ i).mul contDiff_const))

/-- They lie between `0` and `1`. -/
theorem acrossScale_mem (w v : Fin (l + 1) → ℝ) : acrossScale w v ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- **They commute with maps of vertices.** -/
theorem acrossScale_pushforward (w : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1)) :
    acrossScale (w ∘ f) = acrossScale w ∘ ExtSimplex.pushforward f := by
  funext v
  simp only [acrossScale, Function.comp_apply, ExtSimplex.pushforward_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
  refine congrArg (fun r ↦ 1 - Real.smoothTransition r) (Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [(Finset.mem_filter.1 hi).2]

/-- At the times `0` the scale is `1`. -/
theorem acrossScale_zero (s : ExtSimplex l) : acrossScale (fun _ ↦ 0) s.1 = 1 := by
  simp [acrossScale, Real.smoothTransition.zero]

/-- **At the times `1` the scale is `0`.** -/
theorem acrossScale_one (s : ExtSimplex l) : acrossScale (fun _ ↦ 1) s.1 = 0 := by
  simp [acrossScale, s.2, Real.smoothTransition.one]

end TangleGeneral.Higher
