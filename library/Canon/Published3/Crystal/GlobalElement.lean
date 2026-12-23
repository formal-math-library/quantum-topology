/-
The members of the global crystal basis of the negative part, indexed by `B(∞)`.
-/
import Canon.Crystal.IntegralGlobalBasis

/-!
# The elements `G(b)` of the global crystal basis

Let `A_f` be Lusztig's integral form of the negative part of a quantum group.  By Kashiwara's
theorem every member `b` of the crystal `B(∞)` is the class of exactly one element of `A_f ∩ L(∞)`
that the bar involution fixes.  This element is written `G(b)`.

## Main definition

* `Published3.BasisCrystal.globalElement`: the element `G(b)`.
-/

namespace Published3.BasisCrystal

open QuantumGroup QuantumGroup.LusztigAlgebraB

/-- The element `G(b)` of the global crystal basis of the negative part of a quantum group, for a
member `b` of the crystal `B(∞)`: the one member of the basis that has the class `b` in
`L(∞) / q L(∞)`.  It is the one element of the integral form `A_f` and of the lattice `L(∞)` that is
fixed by the bar involution and has this class.

See more: khovanov-lauda-i p.2
See more: standard notion (Enomoto and Kashiwara, Symmetric crystals for gl_∞, arXiv:0704.2817, §2.2, Theorem
2.6 (after Kashiwara, 1991); Kashiwara, Crystal bases and categorifications, arXiv:1809.00114; Beck,
Nakajima, Crystal bases and two-sided cells of quantum affine algebras, arXiv:math/0212253)
See more: standard textbooks -/
noncomputable def globalElement {I : Type*} {C : CartanDatum I} (b : crystal C) :
    LusztigAlgebraB C :=
  Classical.epsilon fun G => G ∈ integralGlobalBasis C ∧
    ∃ x : crystalLattice C, (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x = b.1

end Published3.BasisCrystal
