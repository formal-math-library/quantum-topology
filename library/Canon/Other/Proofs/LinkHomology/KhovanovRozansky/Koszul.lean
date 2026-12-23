import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Basic

/-!
# Koszul matrix factorizations

A pair of sequences `a`, `b` of elements of a ring `R` gives the tensor product of the two-term
factorizations `R → R → R` with maps `a i` and `b i`. Its underlying module is free on the sets
of indices, graded modulo two by their size, and its differential squares to `∑ a i * b i`.
-/

namespace Canon.LinkHomology.KhovanovRozansky

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The sign with which the `i`-th factor acts on the basis vector of `S`: `-1` to the number of
members of `S` after `i`. -/
def koszulSign (S : Finset (Fin m)) (i : Fin m) : R := (-1) ^ (S.filter fun r => i < r).card

/-- The differential of the Koszul factorization `{a, b}`: the tensor product over `R` of the
factorizations `R → R → R` with maps `a i` and `b i`, on the free module with a basis vector for
each set `S` of indices, `S` standing for the product of the odd generators of its members. It
sends the vector of `S` to the sum of `± a i` times that of `S ∪ {i}` for `i ∉ S` and of `± b i`
times that of `S \ {i}` for `i ∈ S`; it exchanges even and odd sets.



-/
def koszulDifferential (a b : Fin m → R) :
    (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R) where
  toFun f S := (∑ i ∈ S, koszulSign (S.erase i) i * a i * f (S.erase i)) +
    ∑ i ∈ Sᶜ, koszulSign S i * b i * f (insert i S)
  map_add' f g := by
    funext S
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
      (Finset.sum_congr rfl fun i _ => by ring)

end Canon.LinkHomology.KhovanovRozansky
