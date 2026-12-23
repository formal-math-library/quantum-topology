import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Additive log-ratio coordinates

The parts of a composition are positive numbers that matter only up to a common factor.  Dividing
them by one of the parts and taking logarithms gives coordinates without constraints, which
identify the open simplex with a real vector space.

## Main definitions

* `Published2.LogRatio.additive r x`: the additive log-ratio transformation of `x` with the
  reference part `r`.
* `Published2.LogRatio.logistic r y`: its inverse, the additive logistic transformation.
-/

noncomputable section

namespace Published2.LogRatio

variable {n : ℕ} (r : Fin (n + 1))

/-- The **additive log-ratio transformation** of a vector `x` of `n + 1` positive numbers: the `n`
logarithms `log (x j / x r)` of the parts `j ≠ r` divided by the reference part `r`, in the order
of the parts.

See more: standard textbooks
Convention: the reference part `r` is any one; the usual choice is the last; a vector with a part that is not positive is outside the domain of the notion and gets the values of Mathlib's `Real.log`. -/
def additive (x : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => Real.log (x (r.succAbove i) / x r)

/-- The **additive logistic transformation**, the inverse of the additive log-ratio transformation:
the point of the standard simplex with the barycentric coordinates `exp (y j) / ∑ k, exp (y k)`,
where `y` is completed by the entry `0` at the reference part `r`.

See more: standard textbooks
Convention: the reference part `r` is any one; the usual choice is the last. -/
def logistic (y : Fin n → ℝ) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun j => Real.exp (r.insertNth (α := fun _ => ℝ) 0 y j) /
      ∑ k, Real.exp (r.insertNth (α := fun _ => ℝ) 0 y k),
    fun _ => div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le), by
      rw [← Finset.sum_div]
      exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'⟩

end Published2.LogRatio
