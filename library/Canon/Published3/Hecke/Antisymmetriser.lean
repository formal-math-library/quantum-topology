/-
The sign representation and the q-antisymmetriser of the Hecke algebra of type A.
-/
import Canon.Hecke.Tower
import Canon.Published2.HeckeSymmetrizer

/-!
# The sign representation and the q-antisymmetriser

The generators of the Hecke algebra with the relation `(g - q) (g + 1) = 0` have the eigenvalues
`q` and `-1`.  They all act by `-1` in the sign representation, whose idempotent is the
q-antisymmetriser.

## Main definitions

* `Published3.Hecke.signRep q n`: the sign representation.
* `Published3.Hecke.antisymmetriser q n`: the q-antisymmetriser.
-/

namespace Published3.Hecke

/-- The **sign representation** of the Hecke algebra on `n` strands with the quadratic relation
`(g - q) (g + 1) = 0`: the algebra homomorphism to the ground ring that sends every generator to
`-1`.

See more: standard textbooks -/
def signRep {R : Type*} [CommRing R] (q : R) (n : ℕ) : HeckeAlgebraB R (q - 1) q n →ₐ[R] R :=
  HeckeAlgebraB.lift (q - 1) q (fun _ => -1) (fun _ => by simp) (fun _ _ _ => rfl)
    fun _ _ _ => rfl

/-- The **q-antisymmetriser** `F_n` of the Hecke algebra on `n` strands with the quadratic relation
`(g - q) (g + 1) = 0`: the sum over all permutations `π` of the elements `(-q)^{-ℓ(π)} g_π`, divided
by the quantum factorial `[n]_{1/q}! = ∑ q^{-ℓ(π)}`, where `ℓ(π)` is the number of inversions of
`π`.  It is the idempotent of the sign representation.

See more: jordans-sl-n-type p.9
Convention: any nonzero `q` in any field; where the quantum factorial vanishes, which the source excludes, the value is 0. -/
noncomputable def antisymmetriser {k : Type*} [Field k] (q : kˣ) (n : ℕ) :
    HeckeAlgebraB k ((q : k) - 1) (q : k) n :=
  Published2.heckeSymmetrizer ((q : k) - 1) (q : k) (-(q : k)⁻¹) n

end Published3.Hecke
