import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Field.Defs

/-!
# The factors of quantum mutations

The automorphism of the skew field of fractions of a quantum torus which mutates its generators in
the direction of a vector `b` multiplies each generator by a rational function of the generator
`X ^ b`. This rational function depends only on an integer `n`, the value of the form of the torus
at `b` and the vector of the generator.

## Main definitions

* `Published2.QuantumTorus.mutationFactor q x n`: the value `P_n(x)` of this rational function.
-/

namespace Published2.QuantumTorus

/-- The **mutation factor** `P_n(x)` with the parameter `q`, for an integer `n` and an element `x`
of a division algebra over a commutative ring `R` in which `q` is a unit. For `r ≥ 0` it is

* `P_{-r}(x) = (1 + q x) (1 + q ^ 3 x) ⋯ (1 + q ^ (2 r - 1) x)`,
* `P_r(x) = ((1 + q ^ (-1) x) (1 + q ^ (-3) x) ⋯ (1 + q ^ (1 - 2 r) x))⁻¹`.

Berenstein and Zelevinsky's automorphism `ρ_{b, ε}` of the skew field of fractions of a quantum
torus sends a generator `X ^ e` to `P_n(x) X ^ e`, where `x = X ^ (ε b)` and `n` is the degree of
`e` with respect to `b`. Fock and Goncharov's conjugation by the quantum dilogarithm of `X_k` sends
`X_i` to `X_i P_n(X_k)`, where `n` is the entry of the exchange matrix at `i` and `k`.

See more: berenstein-zelevinsky-quantum-cluster p.9 ; fock-goncharov-cluster-ensembles p.35
Convention: the parameter `q` is the power `q ^ (ε d / 2)` of the first source and the `q_k` of the second; no factor is zero at the elements `x` of the sources, and if one is zero the inverse is `0`. -/
def mutationFactor {R D : Type*} [CommRing R] [DivisionRing D] [Algebra R D] (q : Rˣ) (x : D)
    (n : ℤ) : D :=
  if n ≤ 0 then ((List.range n.natAbs).map fun k => 1 + (q : R) ^ (2 * k + 1) • x).prod
  else ((List.range n.natAbs).map fun k => 1 + ((q⁻¹ : Rˣ) : R) ^ (2 * k + 1) • x).prod⁻¹

end Published2.QuantumTorus
