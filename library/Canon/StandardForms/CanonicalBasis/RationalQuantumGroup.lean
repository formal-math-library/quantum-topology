/-
The quantum group of lattice data over the field of rational functions.
-/
import Canon.QuantumGroup.IntegralForm

/-!
# The quantum group over `ℚ(q)`

## Main definitions

* `StandardForms.CanonicalBasis.parameter`: the indeterminate `q` of `ℚ(q)`.
* `StandardForms.CanonicalBasis.RationalQuantumGroup R`: the quantum group of the lattice data
  `R` over `ℚ(q)`, at the parameter `q`.
-/

noncomputable section

namespace StandardForms.CanonicalBasis

open QuantumGroup

variable {I : Type*} {C : CartanDatum I}

/-- The parameter of the quantum group over `ℚ(q)`: the indeterminate `q`, as a unit of the
field `ℚ(q)`.

See more: kashiwara-saito-geometric-crystal p.3 -/
abbrev parameter : (RatFunc ℚ)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero

/-- The Drinfeld–Jimbo quantum group `U` over `ℚ(q)` of lattice data: the generators are the
`E_i`, the `F_i` and the `K_μ`, with `μ` in the group of the data; the parameter is the
indeterminate `q`.

See more: khovanov-lauda-iii p.7
See more: kashiwara-saito-geometric-crystal p.3
Convention: the lattice data are those of a root datum or of a weight lattice; any lattice data are allowed. -/
abbrev RationalQuantumGroup {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) : Type _ :=
  Uq (RatFunc ℚ) parameter R

end StandardForms.CanonicalBasis

end
