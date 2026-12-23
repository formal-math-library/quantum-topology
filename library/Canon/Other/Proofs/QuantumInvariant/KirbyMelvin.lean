import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The Gauss sum of a linking form

For a pairing on a finite abelian group with values in `ℚ/ℤ`, the Kirby–Melvin formulas use the
sum of the exponentials of its diagonal values.
-/

noncomputable section

namespace Canon

/-- The number `exp (2πi ε q)` of a class `q` of `ℚ/ℤ` and an integer `ε`, computed on the
representative of `q` in `[0, 1)`; every representative gives the same number. -/
def rationalCircleExp (ε : ℤ) (q : AddCircle (1 : ℚ)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ε * ((AddCircle.equivIco (1 : ℚ) 0 q : ℚ) : ℂ))

/-- The Gauss sum of a `ℚ/ℤ`-valued pairing on an abelian group, such as the linking form on the
torsion of the first homology of a closed oriented 3-manifold: the sum over the group of
`exp (2πi ε λ(y, y))`.

-/
def linkingGaussSum {T : Type*} [AddCommGroup T] (ε : ℤ)
    (lk : T →+ T →+ AddCircle (1 : ℚ)) : ℂ :=
  ∑ᶠ y : T, rationalCircleExp ε (lk y y)

end Canon
