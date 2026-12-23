/-
Iterated braided commutators of two elements of an algebra.
-/
import Canon.Lemmas.QuantumGroup.PBW.Strings

/-!
# Iterated q-commutators

The braided adjoint action of a generator `x_i` of a braided Hopf algebra of diagonal type, applied
`n` times to a generator `x_j`, is an iterated commutator in which one of the two products carries a
scalar.  For a quantum group these are the elements of the quantum Serre relations and of Lusztig's
formula for the braid automorphisms.

## Main definition

* `Published3.QuantumGroup.iteratedQCommutator p r x y n`: the element `(ad_c x)^n (y)`.
-/

namespace Published3.QuantumGroup

/-- The **iterated q-commutator** `(ad_c x)^n (y)` of two elements `x` and `y` of an algebra, for a
braiding `c` of diagonal type with `c (x ⊗ x) = p • (x ⊗ x)` and `c (x ⊗ y) = r • (y ⊗ x)`.  It is
`y` for `n = 0`; and if it is `z` for `n`, then it is the braided commutator
`x * z - (r * p ^ n) • (z * x)` for `n + 1`.

For the generators `x = E_i` and `y = E_j` of a quantum group, `p = q_i ^ 2` and
`r = q_i ^ (a i j)`.

See more: andruskiewitsch-schneider-pointed-hopf p.12
See more: andruskiewitsch-schneider-pointed-hopf p.34
Convention: for any two elements of an algebra over a commutative ring, with the entries `p` and `r` of the braiding matrix as arguments. -/
def iteratedQCommutator {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (p r : k) (x y : A)
    (n : ℕ) : A :=
  QuantumGroup.qString r p x y n

end Published3.QuantumGroup
