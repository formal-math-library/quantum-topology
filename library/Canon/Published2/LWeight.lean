/-
The weight of an ℓ-weight.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The weight of an ℓ-weight

An ℓ-weight of the Borel subalgebra of a quantum loop algebra is a family of invertible power series
`Ψ_i(z)`: the eigenvalues of the series `φ_i^+(z)`, whose constant terms are the elements `k_i`.

## Main definition

* `Published2.LWeight.weight`: the group morphism that takes an ℓ-weight to its constant terms.
-/

namespace Published2.LWeight

/-- The *weight* of an ℓ-weight `Ψ`, the family of the constant terms `Ψ_i(0)`.  It is a morphism of
groups from the ℓ-weights to the weights.

See more: frenkel-hernandez-baxter-s-relations p.9 -/
noncomputable def weight {I : Type*} : (I → (PowerSeries ℂ)ˣ) →* (I → ℂˣ) :=
  (Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom).compLeft I

end Published2.LWeight
