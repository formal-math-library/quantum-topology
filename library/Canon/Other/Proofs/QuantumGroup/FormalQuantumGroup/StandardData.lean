import Canon.Other.Proofs.QuantumGroup.WeylGroup
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs

/-!
# Standard data for the quantum group over formal power series

The PBW basis, the universal R-matrix, the ribbon element and the core subalgebra of the quantum
group over formal power series are made from the Cartan datum of a simple Lie algebra whose short
roots have squared length two, a reduced word of the longest element of its Weyl group and scalings
equal to the symmetrisers of the datum.

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData`: these conditions on a datum, scalings and a word.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

/-- The datum `D` is that of a simple Lie algebra whose short roots have squared length two, the
scalings are its symmetrisers `d_i = (α_i, α_i) / 2` and the word is a reduced word of the longest
element of the Weyl group.


-/
structure IsStandardData {I : Type*} {k : Type*} [CommRing k] (D : CartanDatum I) (d : I → kˣ)
    (w : List I) : Prop where
  /-- The datum is that of a simple Lie algebra. -/
  isSimple : D.IsSimple
  /-- Short roots have squared length two: some symmetriser is one. -/
  exists_d_eq_one : ∃ i, D.d i = 1
  /-- The word is a reduced word of the longest element. -/
  isLongestWord : D.IsLongestWord w
  /-- The scalings are the symmetrisers of the datum. -/
  coe_scaling : ∀ i, (d i : k) = D.d i

/-- The datum of standard data is of finite type. -/
theorem IsStandardData.isFiniteType {I : Type*} {k : Type*} [CommRing k] {D : CartanDatum I}
    {d : I → kˣ} {w : List I} (h : IsStandardData D d w) : D.IsFiniteType :=
  h.isSimple.1

end Canon.FormalQuantumGroup

end
