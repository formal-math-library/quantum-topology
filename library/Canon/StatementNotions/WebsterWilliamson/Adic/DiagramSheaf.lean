import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingMinor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiagramQuotient
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension
import Canon.StatementNotions.WebsterWilliamson.Adic.HalfTwist

/-!
# The sheaf of a labelled diagram

Webster and Williamson extend the constant sheaf on the big Bruhat cell of each crossing of a
labelled diagram to the group of the crossing, and form the exterior product.

## Main definitions

* `WebsterWilliamson.Adic.diagramSheaf D F r`: the sheaf of a labelled diagram.
* `Supplements.WebsterWilliamson.crossingCells D k s`: the open substack where the matrices of the
  crossings in `s` lie in the big Bruhat cells.
-/

open CategoryTheory Limits ZeroObject

noncomputable section

namespace Supplements.WebsterWilliamson

open _root_.WebsterWilliamson LabelledDiagram

/-- The open part of the quotient stack of a labelled diagram where the matrices of the crossings in
the set `s` lie in the big Bruhat cells. -/
def crossingCells (D : LabelledDiagram) (k : Type) [CommRing k] (s : Set D.Crossing) :
    QuotientStack.OpenPart (diagramStack D k) :=
  ⟨fun A _ _ ↦ ⟨{x | ∀ c ∈ s, x (.inr c) ∈ bigCell (D.label (D.ending (.inr (c, 0))))
      (D.label (D.ending (.inr (c, 1)))) A}, fun t x h c hc ↦ (mem_bigCell_iff ..).2
        ((associated_minor c t x).isUnit_iff.2 ((mem_bigCell_iff ..).1 (h c hc)))⟩,
    fun A _ _ x ↦ ⟨.span {∏ c ∈ s.toFinite.toFinset, minor c x}, fun B _ _ f ↦ by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top, map_prod,
        IsUnit.prod_iff]
      simp_rw [map_minor, Set.Finite.mem_toFinset]
      exact forall₂_congr fun c _ ↦ mem_bigCell_iff c _⟩⟩

end Supplements.WebsterWilliamson

namespace WebsterWilliamson.Adic

open Supplements.WebsterWilliamson QuotientStack DerivedCategory

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- Let `j` and `j'` be the inclusions of two open substacks. This is the complex `j'_! j'^* j_* O`
for the constant `ℓ`-adic sheaf `O` on the first one. -/
def openExtension {S : QuotientStack k} (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    (U U' : OpenPart S) : Plus (ModuleSystem S F E) :=
  (extensionByZero F E U').obj ((restriction F E U').mapDerivedPlus.obj
    ((directImage F E U).obj ((Plus.singleFunctor _ 0).obj (constantSheaf _ F E))))

open Classical in
/-- The sheaf `F_L` of a labelled diagram `L`: the exterior product over the crossings of the
complexes `j_* O⟨ab⟩` for the positive crossings and `j_! O⟨ab⟩` for the negative ones. Here `a` and
`b` are the labels of the strands of the crossing, `j` is the inclusion of its big Bruhat cell, `O`
is the constant `ℓ`-adic sheaf, and `⟨1⟩` is the shift by one with the half Tate twist, for the
fixed square root `r` of the number of elements of the finite field.

See more: webster-williamson-geometric-construction-colored p.15
See more: webster-williamson-geometric-construction-colored p.16
Convention: the constant sheaf on the product of the cells is extended by `j_*` across the positive crossings, then by `j_!` across the negative ones; this is the exterior product. The complex is constructible by Deligne's finiteness theorem; if it were not, the value would be zero. -/
def diagramSheaf (D : LabelledDiagram) [NeZero (ℓ : k)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (r : SquareRoot E k) : RationalComplex (diagramStack D k) F E :=
  let K := openExtension F E (crossingCells D k {c | D.IsPositive c})
    (crossingCells D k {c | ¬ D.IsPositive c})
  let d := ∑ᶠ c, D.label (D.ending (.inr (c, 0))) * D.label (D.ending (.inr (c, 1)))
  if h : constructibleComplex _ F E K then (twistShift _ F r d).obj ((ofLattice _ F E).obj ⟨K, h⟩)
  else 0

end WebsterWilliamson.Adic
