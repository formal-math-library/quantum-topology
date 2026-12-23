/-
Changes of height which shift a part of the line by one.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shifts of heights

When a cylinder is stretched to twice its length, heights change by smooth increasing functions
which are the identity below a window and the translation by one above it.

## Main definitions

* `BordismPresentation.ModularFunctor.shiftUp l w`: such a function for the window `[l, l + w]`.
* `BordismPresentation.ModularFunctor.shiftIso l w`: the same as an isomorphism of orders.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The height which is `t` up to `l` and `t + 1` from `l + w`. -/
def shiftUp (l w t : ℝ) : ℝ :=
  t + Real.smoothTransition ((t - l) / w)

variable {l w : ℝ}

/-- Shifts are smooth. -/
theorem contDiff_shiftUp : ContDiff ℝ ∞ (shiftUp l w) :=
  contDiff_id.add (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const w))

/-- A shift moves nothing below its window. -/
theorem shiftUp_of_le (hw : 0 < w) {t : ℝ} (ht : t ≤ l) : shiftUp l w t = t := by
  rw [shiftUp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hw.le), add_zero]

/-- A shift adds one above its window. -/
theorem shiftUp_of_ge (hw : 0 < w) {t : ℝ} (ht : l + w ≤ t) : shiftUp l w t = t + 1 := by
  rw [shiftUp, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hw]; linarith)]

/-- A shift moves upwards by at most one. -/
theorem le_shiftUp (t : ℝ) : t ≤ shiftUp l w t ∧ shiftUp l w t ≤ t + 1 := by
  constructor <;> simp only [shiftUp] <;>
    linarith [Real.smoothTransition.nonneg ((t - l) / w),
      Real.smoothTransition.le_one ((t - l) / w)]

/-- The derivative of a shift is positive. -/
theorem exists_hasDerivAt_shiftUp (hw : 0 < w) (t : ℝ) :
    ∃ d > (0 : ℝ), HasDerivAt (shiftUp l w) d t := by
  have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((t - l) / w)).hasDerivAt
  have h1 : HasDerivAt (fun s => (s - l) / w) (1 / w) t :=
    ((hasDerivAt_id' t).sub_const l).div_const w
  refine ⟨1 + deriv Real.smoothTransition ((t - l) / w) * (1 / w), ?_,
    (hasDerivAt_id' t).add (HasDerivAt.comp (h₂ := Real.smoothTransition) t hd h1)⟩
  have : 0 ≤ deriv Real.smoothTransition ((t - l) / w) :=
    Real.smoothTransition.monotone.deriv_nonneg
  positivity

/-- Shifts increase strictly. -/
theorem strictMono_shiftUp (hw : 0 < w) : StrictMono (shiftUp l w) :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_shiftUp (l := l) hw t
    rwa [hd'.deriv]

/-- Shifts are onto. -/
theorem surjective_shiftUp : Function.Surjective (shiftUp l w) := fun y => by
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show y - 1 ≤ y by linarith)
    contDiff_shiftUp.continuous.continuousOn
    (show y ∈ Icc (shiftUp l w (y - 1)) (shiftUp l w y) from
      ⟨by linarith [(le_shiftUp (l := l) (w := w) (y - 1)).2], (le_shiftUp y).1⟩)
  exact ⟨t, ht⟩

/-- A shift as an isomorphism of the order of the line. -/
def shiftIso (l : ℝ) (hw : 0 < w) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (strictMono_shiftUp (l := l) hw) surjective_shiftUp

/-- The inverse of a shift is smooth. -/
theorem contDiff_shiftIso_symm (hw : 0 < w) : ContDiff ℝ ∞ (shiftIso l hw).symm := by
  choose d hd hd' using exists_hasDerivAt_shiftUp (l := l) hw
  exact (shiftIso l hw).toHomeomorph.contDiff_symm_deriv (fun t => (hd t).ne') hd' contDiff_shiftUp

end BordismPresentation.ModularFunctor

end
