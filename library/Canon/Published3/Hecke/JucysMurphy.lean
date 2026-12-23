/-
The Jucys–Murphy elements of the Hecke algebra of type A.
-/
import Canon.Hecke.Algebra
import Mathlib.Data.List.FinRange

/-!
# Jucys–Murphy elements

In the braid on `n` strands in which one strand runs once around all strands before it, every
crossing is replaced by a standard generator of the Hecke algebra.

## Main definitions

* `Published3.heckeJucysMurphy a b i`: the Jucys–Murphy element of the strand `i`.
-/

namespace Published3

open HeckeAlgebraB

/-- The (multiplicative) Jucys–Murphy element of the strand `i` in the Hecke algebra of type `A` on
`n` strands with the relation `T ^ 2 = a T + b`: the product
`T_(i-1) ⋯ T_1 T_0 T_0 T_1 ⋯ T_(i-1)`, which stands for the braid in which the strand `i` runs once
around all strands before it.  For the first strand it is `1`.

See more: elias-hogancamp-torus-link-homology p.22
Convention: strands and generators are numbered from 0, so that the element of the strand `i` stands for the source's braid `y_(i+1)`; no power of a parameter is split off. -/
def heckeJucysMurphy {R : Type*} [CommRing R] (a b : R) {n : ℕ} (i : Fin n) :
    HeckeAlgebraB R a b n :=
  (((List.finRange i).reverse ++ List.finRange i).map fun j =>
    T a b (j.castLE (Nat.le_sub_one_of_lt i.isLt))).prod

end Published3
