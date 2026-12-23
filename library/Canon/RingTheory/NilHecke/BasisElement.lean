import Canon.RingTheory.NilHecke.Basic

noncomputable section

open Equiv

namespace NilCoxeterAlgebra

/-- The element `u_σ` of the nilCoxeter algebra on `m` generators attached to a permutation `σ` of
`m + 1` letters. If `Equiv.Perm.reducedWord` picks the reduced word `σ = s_{i₁} ⋯ s_{iₖ}`, then
`u_σ` is `u_{i₁} ⋯ u_{iₖ}`, with the factors in that same order and `uᵢ = T S i` the `i`-th
generator over the coefficient semiring `S`.

See more: lauda-categorification-quantum-sl2 p.14
Convention: the source's `NC_a` over the integers is `NilCoxeterAlgebra ℤ n` with `n + 1 = a`; the coefficients are any commutative semiring `R`, and generators and letters are numbered from `0`. -/
def basisElement (S : Type*) [CommSemiring S] {m : ℕ} (σ : Perm (Fin (m + 1))) :
    NilCoxeterAlgebra S m :=
  List.prod <| List.map (T S) <| Perm.reducedWord m σ

end NilCoxeterAlgebra
