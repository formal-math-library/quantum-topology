import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Tropical values of positive rational functions

A positive rational function on a torus, a quotient of Laurent polynomials with non-negative
integer coefficients, has a value at the integral tropical points of the torus.

## Main definition

* `Published3.Cluster.HasTropicalValue`: the value of a positive rational function at a tropical
  point.
-/

namespace Published3.Cluster

variable {ι k : Type*} [Field k] [CharZero k]

/-- The rational function `f` in the variables `X i` is positive, and its **tropical value** at the
tropical point `n` is `t`, in the tropical semifield of the integers with minimum as sum and `+` as
product. So `f` is a quotient of two non-zero polynomials with non-negative integer coefficients,
and `t` is the least weight of a monomial of the numerator minus the least weight of a monomial of
the denominator, where `X i` has the weight `n i`. At the basis vector of the variable `X j` the
weight of a monomial is its exponent of `X j`.

The tropical points of the torus with the coordinates `X i` are the homomorphisms of semifields from
the positive rational functions to the integers; the point with the values `n i` at the `X i` has
the value `t` at `f`.

See more: ghkk-canonical-bases-cluster p.34
See more: ghkk-canonical-bases-cluster p.35
Convention: the min-plus tropicalisation, which the source calls geometric; numerator and denominator are polynomials, which is no restriction, as a monomial can be cancelled. -/
def HasTropicalValue (n : ι → ℤ) (f : FractionRing (MvPolynomial ι k)) (t : ℤ) : Prop :=
  ∃ (P Q : MvPolynomial ι ℕ) (p q : ℤ),
    IsLeast {w | ∃ a ∈ P.support, w = Finsupp.weight n a} p ∧
      IsLeast {w | ∃ a ∈ Q.support, w = Finsupp.weight n a} q ∧
      f = algebraMap _ _ (P.map (Nat.castRingHom k)) / algebraMap _ _ (Q.map (Nat.castRingHom k)) ∧
        t = p - q

end Published3.Cluster
