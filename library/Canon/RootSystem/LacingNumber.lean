/-
The ratio of the square lengths of the long and the short roots of a Cartan datum.
-/
import Canon.RootSystem.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.Lattice.Nat

/-!
# The ratio of the root lengths of a Cartan datum

The roots of an indecomposable Cartan datum of finite type have at most two lengths.  The ratio
`D` of the square length of a long root to that of a short root, the lacing number of the datum,
is `1`, `2` or `3`; it enters the order of the root of unity of a quantum group at a given level.

In a datum that is not indecomposable the lengths of roots of different components have no
common scale, as the symmetrizers of each component can be multiplied by a factor of their own.
The definition is therefore made for indecomposable data, with the value `0` for the others.
(`CartanDatum.lacingNumber` of `Canon.RootSystem.Highest` is the same number.)

## Main definitions

* `CartanDatum.rootLengthRatio`: the ratio of the square lengths of the long and the short roots
  of an indecomposable datum.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

open Classical in
/-- The ratio `D` of the square lengths of the long and the short roots of an indecomposable
Cartan datum, its lacing number: the square length of a long root divided by that of a short
root.  It is `1` for the types `A`, `D`, `E`, it is `2` for `B`, `C`, `F₄` and it is `3` for
`G₂`.  The symmetrizers of an indecomposable datum are determined by its Cartan matrix up to a
common factor, so the number depends on the Cartan matrix alone.

See more: sawin-roots-of-unity p.5
Convention: the roots of an indecomposable datum have the square lengths of its simple roots, finitely many and positive; the greatest is divided by the least and rounded down, which changes nothing in finite type. A datum that is not indecomposable (an empty index type included) has the value `0`. -/
noncomputable def rootLengthRatio : ℕ :=
  if C.IsIndecomposable then
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat
  else 0

end CartanDatum

end QuantumGroup
