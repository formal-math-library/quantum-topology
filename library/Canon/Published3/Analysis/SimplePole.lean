/-
Linear differential equations with a simple pole: resonance and the normal form of solutions.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Linear differential equations with a simple pole

A linear differential equation `Y' = (C / t + R t) Y`, with values in an algebra such as that of
the square matrices, has a simple pole at `t = 0` with residue `C` when `R` is analytic there. If
no two eigenvalues of `C` differ by a positive integer, it has exactly one fundamental solution of
the form `H t * t ^ C` with `H` analytic at `0` and `H 0 = 1`.

## Main definitions

* `Published3.IsNonResonant C`: no two eigenvalues of `C` differ by a positive integer, stated
  through the operators `m - ad C`.
* `Published3.IsNormalFormSolution C R Y`: `Y` is the fundamental solution in normal form.
-/

namespace Published3

/-- The residue `C` of a simple pole is *non-resonant*: for every positive integer `m` the operator
`m - ad C`, which sends `x` to `m x - (C x - x C)`, is bijective.  For an operator of a
finite-dimensional complex vector space, or a complex square matrix, this says that no two
eigenvalues of `C` differ by a positive integer.

Original citation: Coddington, Levinson, Theory of Ordinary Differential Equations.
See more: standard notion (Novikov and Yakovenko, Lectures on meromorphic flat connections, arXiv:math/0212334,
§6.1)
Convention: the condition is usually stated through the eigenvalues of a complex matrix; `m - ad C` gives the same condition there and makes sense in every ring. -/
def IsNonResonant {A : Type*} [Ring A] (C : A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → Function.Bijective fun x : A => m • x - (C * x - x * C)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (C : A) (R Y : ℝ → A)

/-- The function `Y` is the *fundamental solution in normal form*, for small positive `t`, of the
linear differential equation `Y' = (C / t + R t) Y` with a simple pole of residue `C` at `0`: it
solves the equation and is `Y t = H t * t ^ C`, where `H` is analytic at `0` with `H 0 = 1` and
`t ^ C` is `exp (log t • C)`.

Original citation: Coddington, Levinson, Theory of Ordinary Differential Equations.
See more: standard notion (Novikov and Yakovenko, Lectures on meromorphic flat connections, arXiv:math/0212334,
§6.1)
Convention: a standard treatment lets `t` be complex, where `t ^ C` has many values; here `t` is a positive real number and `log t` its real logarithm. The function `Y` is looked at near `0` only. -/
def IsNormalFormSolution : Prop :=
  ∃ H : ℝ → A, AnalyticAt ℝ H 0 ∧ H 0 = 1 ∧ ∃ r > 0, ∀ t ∈ Set.Ioo 0 r,
    Y t = H t * NormedSpace.exp (Real.log t • C) ∧ HasDerivAt Y ((t⁻¹ • C + R t) * Y t) t

end Published3
