/-
Curves in a plane of constant depth.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Planar curves

A curve in a plane of constant depth moves without depth, also at the ends of its interval.

## Main results

* `BordismPresentation.ModularFunctor.deriv_fst_eq_zero_of_eqOn`.
-/

open Set

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A curve in a plane of constant depth on the unit interval has velocity without depth there. -/
theorem deriv_fst_eq_zero_of_eqOn {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {x₀ : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 = x₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv γ s).1 = 0 :=
  (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _
    (hasFDerivAt_fst.comp_hasDerivAt s (hγ s).hasDerivAt).hasDerivWithinAt
    ((hasDerivWithinAt_const s _ x₀).congr h (h s hs))

end BordismPresentation.ModularFunctor

end
