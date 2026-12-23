import Mathlib.Analysis.Complex.Basic

/-!
# Blaschke factors

A Blaschke factor is the linear fractional transformation that maps the unit disc onto itself and
takes a given point of the disc to the centre.

## Main definitions

* `Published3.blaschkeFactor a z`: the Blaschke factor of `a` at `z`.
-/

namespace Published3

open scoped ComplexConjugate

/-- The **Blaschke factor** `φ_a(z) = (z - a) / (1 - ā z)` of the complex number `a`. When `a` lies
in the open unit disc this is a biholomorphic map of the disc onto itself, and `a` is its only zero.

See more: Lebl, Guide to Cultivating Complex Analysis, §3.5.2, Proposition 3.5.2
Convention: there is no constant `-ā / |a|` in front, as there is in infinite products; at the pole `z = 1 / ā` the value is `0`. -/
noncomputable def blaschkeFactor (a z : ℂ) : ℂ :=
  (z - a) / (1 - conj a * z)

end Published3
