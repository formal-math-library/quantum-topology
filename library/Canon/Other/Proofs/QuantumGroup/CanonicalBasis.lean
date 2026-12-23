import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Form

/-!
# Lusztig's canonical basis of `f`

The signed basis of the integral form, cut out by bar invariance and the norm condition, and the
canonical basis, in which the signs are fixed by induction on leading terms.

## Main definitions

* `Canon.NegativeHalf.signedBasis`: the elements of the canonical basis and their negatives.
* `Canon.NegativeHalf.canonicalBasis`: the canonical basis.
-/

noncomputable section

namespace Canon.NegativeHalf

variable {I : Type*}

/-- The signed canonical basis: the elements `x` of the integral form with `bar x = x` and
`(x, x) ∈ 1 + q ℤ[[q]]`. By Lusztig's theorem these are the elements of the canonical basis and
their negatives.


-/
def signedBasis (D : CartanDatum I) : Set (NegativeHalf D) :=
  {x | x ∈ integralForm D ∧ bar x = x ∧ IsCongrModQ (form D x x) 1}

/-- The elements of the canonical basis: `1`, and each element `x` of the signed basis such that,
for some `i`, some `n > 0` and some element `y` of the canonical basis outside `θ_i f`, the
difference `x - θ_i^(n) * y` lies in `θ_i^(n+1) f`. Thus the sign of `x` is the one that makes
the leading term `θ_i^(n) * y` occur with coefficient `+1`.


-/
inductive IsCanonical (D : CartanDatum I) : NegativeHalf D → Prop
  | one : IsCanonical D 1
  | leading (i : I) (n : ℕ) (x y : NegativeHalf D) (hn : 0 < n) (hx : x ∈ signedBasis D)
      (hy : IsCanonical D y) (hyi : ∀ z, y ≠ theta i * z)
      (hlead : ∃ z, x - dividedPower i n * y = theta i ^ (n + 1) * z) : IsCanonical D x

/-- Lusztig's canonical basis `B` of `f`, as a set.



-/
def canonicalBasis (D : CartanDatum I) : Set (NegativeHalf D) := {x | IsCanonical D x}

end Canon.NegativeHalf

end
