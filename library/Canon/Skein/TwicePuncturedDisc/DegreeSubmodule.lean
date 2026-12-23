/-
The submodules `V_n` of the polynomial ring in `x₁`, `x₂`, `y`.
-/
import Canon.Skein.TwicePuncturedDisc.Degree
import Mathlib.Algebra.Group.Even
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The submodules `V_n`

In the polynomial ring `R[x₁, x₂, y]`, with which Lê identifies the skein algebra of the
twice-punctured disc, `V_n` consists of the polynomials all of whose monomials have left degree
at most `n`, right degree at most `n` and even double degree.  It is spanned by the monomials
`x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` with `a₁ + b ≤ n`, `a₂ + b ≤ n` and `a₁ + a₂` even.

## Main definitions

* `Skein.TwicePuncturedDisc.degreeSubmodule R n`: the submodule `V_n` of
  `MvPolynomial (Fin 3) R`.
-/

namespace Skein.TwicePuncturedDisc

/-- The submodule `V_n` of the polynomial ring `R[x₁, x₂, y]` over a commutative ring `R`: the
polynomials `p` such that every monomial occurring in `p` with a coefficient that is not zero
has left degree at most `n`, right degree at most `n` and even double degree.

See more: le-roots-of-unity p.12
Convention: the polynomial ring is `MvPolynomial (Fin 3) R`, the variables `x₁`, `x₂`, `y` having the indices `0`, `1`, `2` as for `Skein.TwicePuncturedDisc.leftDegree`. -/
noncomputable def degreeSubmodule (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (MvPolynomial (Fin 3) R) :=
  MvPolynomial.restrictSupport R
    {m | leftDegree m ≤ n ∧ rightDegree m ≤ n ∧ Even (doubleDegree m)}

end Skein.TwicePuncturedDisc
