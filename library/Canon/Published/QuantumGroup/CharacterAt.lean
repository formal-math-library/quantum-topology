/-
The character of a representation of the restricted quantum group at a point of the torus.
-/
import Canon.QuantumGroup.RestrictedWeight
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The character of a representation at the point `q ^ (2 (x + ρ))`

Let `C` be the Cartan datum of a simple Lie algebra, with Weyl vector `ρ`, and let `V` be a
finite-dimensional representation of its restricted quantum group at a root of unity `q`.  The
character of `V` is the function on the maximal torus whose value at a point `t` is the sum of the
`dim V_μ · μ(t)` over the weights `μ` of `V`, as in Jantzen's *Lectures on Quantum Groups*.  A
weight `y` gives a point `q ^ (2 y)` of the torus, at which the weight `μ` has the value
`q ^ (2 (μ, y))`.

* `Published.QuantumGroup.characterAt`: the value of the character at the point
  `q ^ (2 (x + ρ))`.  For `x = 0` it is the quantum dimension of `V`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K] {q : Kˣ}
  {V : Type*} [AddCommGroup V] [Module K V]

/-- The value `χ_V (q ^ (2 (x + ρ))) = ∑ μ, dim V_μ · q ^ (2 (μ, x + ρ))` of the character of a
finite-dimensional representation `V` of type 1 of the restricted quantum group at `q`, at the point
of the maximal torus given by a weight `x`.  The sum runs over the weights `μ` of `V`.

The form is the invariant form in which the short roots have square length `2`.  Its values on
weights are fractions with the determinant `D` of the Cartan matrix as denominator, so the value
needs a `D`-th root `s` of `q`, and `q ^ (2 (μ, x + ρ))` is `s` to the power `2 D (μ, x + ρ)`.

See more: standard textbooks
Convention: `q = s ^ D`, `D` the determinant of the Cartan matrix, though any unit `s` is allowed; weights are given in the fundamental weights; for a datum that is not simple the form is that of the symmetrizers; outside type 1 only the weight spaces count; infinite dimensions and infinite sums count as 0. -/
noncomputable def characterAt
    (φ : RestrictedUq (RootDatum.rootLattice C) K q →ₐ[K] Module.End K V) (s : Kˣ) (x : I → ℤ) :
    K :=
  ∑ᶠ μ : I → ℤ, (Module.finrank K (RestrictedUq.weightSpace φ μ) : K) *
    ((s ^ (2 * C.scaledWeightForm μ (x + C.rho)) : Kˣ) : K)

end Published.QuantumGroup
