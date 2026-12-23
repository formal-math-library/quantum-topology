import Canon.Lemmas.Links3.Nichols.SkewDerivation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Nichols algebras of diagonal type

The tensor algebra of a vector space with a braiding has a largest homogeneous ideal in the degrees
at least two that is stable under the skew derivations. Its quotient is the Nichols algebra of the
space, such as the positive half of a quantum group. Here the braiding is of diagonal type.

## Main definitions

* `Published3.nicholsIdeal q`: the ideal, for the braiding matrix `q`.
* `Published3.NicholsAlgebra q`: the Nichols algebra.
-/

namespace Published3

open FreeAlgebra Nichols

variable {k I : Type*} [Field k] [DecidableEq I]

/-- The **ideal of the Nichols algebra** in the free algebra, for the braiding matrix `q`: the
elements all of whose iterated right skew derivatives have no constant term. It is the largest
homogeneous ideal in the degrees at least two that is stable under the skew derivations.

See more: lentner-frobenius-homomorphism-lusztig p.7 -/
def nicholsIdeal (q : I → I → kˣ) : Ideal (FreeAlgebra k I) where
  carrier := {a | ∀ w, algebraMapInv (wordDerivation q w a) = 0}
  zero_mem' w := by simp
  add_mem' ha hb w := by rw [map_add, map_add, ha w, hb w, add_zero]
  smul_mem' b _ ha := wordDerivation_mul_left ha b

instance (q : I → I → kˣ) : (nicholsIdeal q).IsTwoSided :=
  ⟨fun b ha => wordDerivation_mul_right ha b⟩

/-- The **Nichols algebra** of a braiding of diagonal type with the matrix `q`: the free algebra on
the generators `x i` modulo the largest homogeneous ideal in the degrees at least two that is stable
under the skew derivations.

See more: lentner-frobenius-homomorphism-lusztig p.7
Convention: the algebra only, without the braided coproduct; the projection from the free algebra is `Ideal.Quotient.mkₐ k (nicholsIdeal q)`. -/
abbrev NicholsAlgebra (q : I → I → kˣ) : Type _ := FreeAlgebra k I ⧸ nicholsIdeal q

end Published3
