/-
The pivotal element on the quantum symmetric powers of the vector representation.
-/
import Canon.Published2.QuantumSymmetricPower
import Canon.QuantumInvariant.WeightForm

/-!
# The pivotal element on the quantum symmetric powers

* `Published2.QuantumSymmetricPower.pivot q N n hq`: the action of `K_(-2ρ)`, with which a strand
  coloured by the `n`-th quantum symmetric power is closed.
-/

namespace Published2.QuantumSymmetricPower

open QuantumGroup

variable {k : Type*} [Field k]

/-- The action of the pivotal element `K_(-2ρ)` on the `n`-th quantum symmetric power of the vector
representation of `U_q(sl_N)`, where `2ρ` is the sum of the positive roots: it scales a monomial
`x^a` by `q ^ -((N - 1) a_1 + (N - 3) a_2 + ⋯ + (1 - N) a_N)`. A strand with this colour is closed
by the quantum trace, the trace of the composite with this operator.

See more: garoufalidis-le-q-holonomic p.31
Convention: for the comultiplication `Δ(E_i) = E_i ⊗ K_i + 1 ⊗ E_i` of the library the square of the antipode is conjugation by `K_(2ρ)`, and the quantum trace with `K_(-2ρ)` closes the first strand of a braid, that with the inverse `K_(2ρ)` the last one; `q² ≠ 1` as for the representation. -/
noncomputable def pivot (q : kˣ) (N n : ℕ) (hq : q ^ 2 ≠ 1) :
    Module.End k (Finset.finAntidiagonal N n →₀ k) :=
  slRep q N n hq (Uq.K k q (RootDatum.rootLattice (glCartan N)) (-(glCartan N).twoRho))

end Published2.QuantumSymmetricPower
