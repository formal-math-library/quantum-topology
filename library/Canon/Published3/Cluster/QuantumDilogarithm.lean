/-
The difference relation of the quantum dilogarithm.
-/
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The quantum dilogarithm and its difference relation

The quantum dilogarithm `Ψ_q(x) = 1 / ((1 + q x) (1 + q³ x) (1 + q⁵ x) ⋯)` is the power series in
`x` with constant term `1` that is multiplied by `1 + q x` when `x` is replaced by `q² x`.  Where
`x` is a monomial of a quantum torus, this relation says how conjugation by `Ψ_q(x)` changes the
other monomials.

## Main definition

* `Published3.IsQuantumDilogarithm q Ψ`: the series `Ψ` is the quantum dilogarithm `Ψ_q`.
-/

namespace Published3

open PowerSeries

/-- The power series `Ψ` in `x` is the **quantum dilogarithm** `Ψ_q(x)`, also called the
`q`-exponential: its constant term is `1` and it satisfies `Ψ(q² x) = (1 + q x) Ψ(x)`.

See more: fock-goncharov-cluster-ensembles p.33
See more: fock-goncharov-cluster-ensembles p.33
See more: fock-goncharov-quantum-dilogarithm p.6
Convention: `q` is any element of a commutative ring `R` that contains the coefficients; the relation determines the series when no `1 - q ^ (2 * n)`, `n ≥ 1`, is a zero divisor, and it has no solution in a domain when `q` is a root of unity. -/
def IsQuantumDilogarithm {R : Type*} [CommRing R] (q : R) (Ψ : PowerSeries R) : Prop :=
  constantCoeff Ψ = 1 ∧ rescale (q ^ 2) Ψ = (1 + C q * X) * Ψ

end Published3
