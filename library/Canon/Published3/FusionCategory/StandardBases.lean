import Canon.Published3.FusionCategory.MatrixCategory
import Canon.Published3.FusionCategory.SplittingBases

/-!
# The standard bases of the fusion category of a system of F-symbols

A system of F-symbols gives a fusion category, whose objects are the direct sums of labels. In this
category each splitting space of three labels that the fusion rules allow has a standard basis
vector.

* `Published3.FSymbolSystem.standardBases`: the splitting bases that these vectors form.
-/

universe v u

namespace Published3

open CategoryTheory

/-- The **standard bases** of the fusion category of a system `T` of F-symbols. The object of the
label `a` is the simple object `[a]`, the family with the only member `a`. The product of `[a]` and
`[b]` is the direct sum of the objects `[c]` for the labels `c` that occur in the product of `a` and
`b`. The basis vector of the splitting space `V_c^{ab}` is the inclusion of the summand `[c]`, and
the dual basis vector is the projection onto it.

See more: kitaev-anyons p.97
See more: kitaev-anyons p.99
Convention: the category is written in coordinates: an object is a finite family of labels, for the direct sum of the simple objects with these labels, and a morphism is a matrix of scalars. -/
noncomputable def FSymbolSystem.standardBases {k : Type v} [CommRing k] {S : Type u} [Fintype S]
    [DecidableEq S] (T : FSymbolSystem k S) : SplittingBases k T.MatrixCat T.N T.vacuum where
  toRealization := FusionMat.realization T.coherent
  unitIso := Iso.refl _
  isUnital := FusionMat.realization_isUnital T.coherent

end Published3
