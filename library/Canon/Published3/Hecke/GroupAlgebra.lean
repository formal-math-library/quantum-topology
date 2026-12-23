/-
The Hecke algebra of type A at q = 1.
-/
import Canon.Braid.Perm
import Canon.Hecke.Tower
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The Hecke algebra of type `A` at `q = 1`

At `q = 1` the quadratic relation `x ^ 2 = (q - 1) x + q` of the Hecke algebra becomes `x ^ 2 = 1`,
and the relations are those of the transpositions of neighbours in the symmetric group.

## Main definitions

* `Published3.heckeToGroupAlgebra R n`: the map from the Hecke algebra with `q = 1` on `n` strands
  to the group algebra of the symmetric group on `n` points.
-/

noncomputable section

namespace Published3

open HeckeAlgebraB Braid.BraidGroup

/-- The specialisation of the Hecke algebra at `q = 1`: the algebra map `H_n(1) → R[S_n]` from the
Hecke algebra of type `A` with the relation `x ^ 2 = 1` to the group algebra of the symmetric group
that sends each standard generator to the transposition of two neighbouring points.  It is an
isomorphism.

See more: birman-brendle-braids-survey p.47
Convention: the coefficients are any commutative ring `R`; points and generators are numbered from 0, and `T i` goes to the transposition of `i` and `i + 1`. -/
def heckeToGroupAlgebra (R : Type*) [CommRing R] (n : ℕ) :
    HeckeAlgebraB R 0 1 n →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  lift 0 1 (fun i => MonoidAlgebra.of R (Equiv.Perm (Fin n)) (adjSwap n i))
    (fun i => by rw [← map_mul, adjSwap, Equiv.swap_mul_self, zero_smul, zero_add, map_one, map_one])
    (fun i j h => by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, adjSwap_braid n i j h.symm])
    (fun i j h => by rw [← map_mul, ← map_mul, adjSwap_comm n i j h])

end Published3
