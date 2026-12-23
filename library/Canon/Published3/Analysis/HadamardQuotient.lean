/-
Hadamard's lemma: the difference quotient of a smooth map extended to the time zero.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The quotient of Hadamard's lemma

For a map `f` of class `C¹` the difference quotient `t⁻¹ (f (a + t v) - f a)` extends to `t = 0` as
the integral over `u ∈ [0, 1]` of the derivative of `f` at `a + u t v` along `v`.  The extension is
smooth in `(t, v)` when `f` is smooth.

## Main definitions

* `Published3.hadamardQuotient f a q`: the extended difference quotient at `q = (t, v)`.
-/

namespace Published3

/-- The **extended difference quotient** of a map `f` from a normed space to a Banach space at the
point `a`: the function of `q = (t, v)`, a real number and a vector, whose value is the integral
over `u ∈ [0, 1]` of the derivative of `f` at the point `a + u t v` in the direction `v`.  For `f`
of class `C¹` it is the continuous function `g` with `f (a + t v) - f a = t g (t, v)`, and its value
at `(1, x - a)` is the quotient of Hadamard's lemma.

See more: standard notion (extended difference quotient of a map of class C¹; W. Bertram, H. Glöckner and K.-H. Neeb, Differential calculus over general base fields and rings)
Convention: `f` is of class `C¹` in the source; here it is any map, whose derivative is zero at the points where it is not differentiable, and the integral is zero when the derivative is not integrable along the segment. -/
noncomputable def hadamardQuotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E → F) (a : E) (q : ℝ × E) : F :=
  ∫ u in (0 : ℝ)..1, fderiv ℝ f (a + (u * q.1) • q.2) q.2

end Published3
