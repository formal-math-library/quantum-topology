/-
Weak derivatives of locally integrable functions on an open set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Weak derivatives

A locally integrable function `g` on an open set `U` is the weak derivative of `f` in a direction if
integration by parts holds against all smooth functions with compact support in `U`.  It is unique
up to a null set, and a continuously differentiable function has its derivatives as weak ones.

## Main definitions

* `Published2.WeakDerivative.IsWeakDerivOn U v f g`: the function `g` is the weak derivative of `f`
  along the vector `v` on `U`.
* `Published2.WeakDerivative.IsWeakGradientOn U f g`: the functions `g i` are the weak partial
  derivatives of the function `f` on the open set `U` of `ℝⁿ`.
-/

namespace Published2.WeakDerivative

open MeasureTheory
open scoped ContDiff

/-- The function `g` is the **weak derivative** of the function `f` along the vector `v` on the open
set `U` of a finite-dimensional real vector space: both are locally integrable on `U`, and for every
smooth real function `w` with compact support in `U` the integral of `w • g` is minus the integral
of `(∂ᵥ w) • f`.

See more: standard textbooks
Convention: values in a real Banach space; the measure is the volume of the space, any multiple of which gives the same notion; what `f` and `g` are off `U` or on a null set plays no part. -/
structure IsWeakDerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (U : Set E) (v : E) (f g : E → V) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The function is locally integrable. -/
  locallyIntegrableOn : LocallyIntegrableOn f U
  /-- The weak derivative is locally integrable. -/
  locallyIntegrableOn_deriv : LocallyIntegrableOn g U
  /-- Integration by parts against the test functions. -/
  integral_smul : ∀ w : E → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ U →
    ∫ x, w x • g x = -∫ x, fderiv ℝ w x v • f x

/-- The functions `g i` are the **weak partial derivatives** `∂ᵢ f` of the function `f` on the open
set `U` of `ℝⁿ`, and form its weak gradient: each `g i` is the weak derivative of `f` along the
`i`-th vector of the standard basis.

See more: standard textbooks
Convention: points of `ℝⁿ` are functions on a finite set of indices. -/
def IsWeakGradientOn {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (U : Set (ι → ℝ)) (f : (ι → ℝ) → V)
    (g : ι → (ι → ℝ) → V) : Prop :=
  ∀ i, IsWeakDerivOn U (Pi.single i 1) f (g i)

end Published2.WeakDerivative
