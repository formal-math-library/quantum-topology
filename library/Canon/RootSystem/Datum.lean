/-
Normalised Cartan data, and Cartan data with a factor of type `G₂`.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Data.Fintype.Powerset

/-!
# Normalised Cartan data and factors of type `G₂`

Let `C` be a Cartan datum on an index type `I`, with Cartan matrix `a` and symmetrizers `d`.
The Dynkin diagram of `C` has the vertex set `I`, and two distinct indices `i`, `j` are joined
when `a i j ≠ 0`.  Its connected components correspond, for a datum of finite type, to the
simple factors of the Lie algebra.

## Main definitions

* `CartanDatum.IsNormalized`: the index type is finite and every connected component has an
  index with symmetrizer `1`.
* `CartanDatum.HasFactorG2`: some connected component is of type `G₂`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- Two indices are linked when their Cartan integer is negative.  As the diagonal Cartan
integers are `2` and the others are nonpositive, these are the pairs of distinct indices with
nonzero Cartan integer, the edges of the Dynkin diagram. -/
def IsLinked (i j : I) : Prop :=
  C.cartan i j < 0

/-- A finite set of indices is a union of connected components of the Dynkin diagram when no
index in it is linked to an index outside it. -/
def IsComponentUnion (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, ¬ C.IsLinked i j

/-- The Cartan datum on a finite index type is normalised: every nonempty set of indices that
is a union of connected components of the Dynkin diagram contains an index with symmetrizer
`1`.  So every connected component has a simple root `α_j` of square length `2 * d j = 2`; for
a datum of finite type, the invariant form gives the short roots of every simple factor of the
Lie algebra the square length `2`.

See more: sawin-roots-of-unity p.5
Convention: the normalisation is a property of the symmetrizers of a datum on a finite index type, asked of every union of connected components, that is, of every connected component; for an indecomposable datum it says that some symmetrizer is `1`. -/
def IsNormalized [Finite I] : Prop :=
  ∀ S : Finset I, S.Nonempty → C.IsComponentUnion S → ∃ j ∈ S, C.d j = 1

instance [Fintype I] [DecidableEq I] : Decidable C.IsNormalized := by
  unfold IsNormalized IsComponentUnion IsLinked
  haveI (i j : I) (n : ℤ) : Decidable (C.cartan i j < n) := Int.decLt _ _
  haveI (i j : I) (n : ℤ) : Decidable (n < C.cartan i j) := Int.decLt _ _
  infer_instance

/-- The Cartan datum has a factor of type `G₂`: there are two indices `i`, `j` with Cartan
integers `a i j = -3` and `a j i = -1`, neither of which is linked to a third index.  So
`{i, j}` is a connected component of the Dynkin diagram with the Cartan matrix of `G₂`; for a
datum of finite type, the Lie algebra has a simple factor of type `G₂`.

See more: barrett-westbury-pl-invariants p.27 -/
def HasFactorG2 : Prop :=
  ∃ i j, C.cartan i j = -3 ∧ C.cartan j i = -1 ∧
    ∀ k, k ≠ i → k ≠ j → ¬ C.IsLinked i k ∧ ¬ C.IsLinked j k

instance [Fintype I] [DecidableEq I] : Decidable C.HasFactorG2 := by
  unfold HasFactorG2 IsLinked
  haveI (i j : I) (n : ℤ) : Decidable (C.cartan i j = n) := Int.instDecidableEq _ _
  haveI (i j : I) (n : ℤ) : Decidable (C.cartan i j < n) := Int.decLt _ _
  haveI (i j : I) (n : ℤ) : Decidable (n < C.cartan i j) := Int.decLt _ _
  infer_instance

end CartanDatum

end QuantumGroup
