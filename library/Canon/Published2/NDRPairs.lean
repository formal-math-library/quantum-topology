import Canon.Published2.Cofibration
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# The category of NDR pairs

Unreduced generalised homology theories are functors on the category `K₂` of the pairs `(X, A)` of a
compactly generated space `X` and a subspace `A` that is a neighbourhood deformation retract.

## Main definitions

* `Published2.NDRPairs.isNDRPair`: the pairs that belong to this category.
* `Published2.NDRPairs.K₂`: the category.
-/

universe u

open CategoryTheory

namespace Published2.NDRPairs

/-- A pair of spaces `(X, A)` is an **NDR pair of compactly generated spaces** if `X` is a compactly
generated weak Hausdorff space and `A` is a neighbourhood deformation retract in `X`.  The subspace
`A` may be empty.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.141.
See more: May, A Concise Course in Algebraic Topology, Ch. 6 §4 (NDR-pair)
Convention: weak Hausdorff spaces are allowed, where compactly generated spaces are often required to be Hausdorff. -/
def isNDRPair : ObjectProperty TopPair.{u} := fun P ↦
  CompactlyGeneratedSpace P.fst ∧ WeakHausdorffSpace.{u} P.fst ∧
    Cofibration.IsNDRPair (Set.range P.map)

/-- The **category `K₂` of NDR pairs**: its objects are the NDR pairs `(X, A)` of compactly
generated spaces, the case of an empty `A` included, and its morphisms are the maps of pairs.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.243.
See more: Malkiewich, Spectra and stable homotopy theory; Schwede, Global homotopy theory,
arXiv:1802.09382, Definition A.1
Convention: weak Hausdorff spaces are allowed, where compactly generated spaces are often required to be Hausdorff. -/
def K₂ : Type (u + 1) :=
  isNDRPair.{u}.FullSubcategory
  deriving Category

end Published2.NDRPairs
