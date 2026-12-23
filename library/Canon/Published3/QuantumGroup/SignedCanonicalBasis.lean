/-
Lusztig's signed basis of the algebra `f`.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis

/-!
# The signed canonical basis

Lusztig finds his canonical basis `B` of the algebra `f`, the negative half of a quantum group, in
two steps. First the bar involution and the form determine the set `B ∪ -B`; then the signs are
fixed.

* `Published3.QuantumGroup.signedCanonicalBasis C`: the signed basis `B ∪ -B`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- Lusztig's **signed basis** `B ∪ -B` of the algebra `f` of the Cartan datum `C`: the homogeneous
elements `x` of the integral form of `f` that the bar involution fixes and that satisfy
`(x, x) ∈ 1 + q ℤ[[q]]` for Lusztig's form. It consists of the elements of the canonical basis `B`
and their negatives.

Original citation: Lusztig, Introduction to Quantum Groups.
See more: standard notion (Xiao–Xu–Zhao, Tame quivers and affine bases I, arXiv:2107.03095, Section 3.7)
Convention: the expansion is at q = 0, where Lusztig's book has v⁻¹ in place of q; homogeneous means that x lies in a weight space. -/
def signedCanonicalBasis {I : Type*} (C : CartanDatum I) : Set (LusztigAlgebraB C) :=
  LusztigAlgebraB.signedBasis C

end Published3.QuantumGroup

end
