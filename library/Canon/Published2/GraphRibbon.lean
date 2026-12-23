/-
The category of coloured ribbon graphs is a ribbon category.
-/
import Canon.Lemmas.RibbonDiagram.RowRibbon
import Canon.RibbonDiagram.GraphCat
import Canon.TensorCat.RibbonStructure

/-!
# The ribbon category of coloured ribbon graphs

Let `C` be a monoidal category with duals.  The rows of signed colours and the isotopy classes of
`C`-coloured ribbon graphs between them form a monoidal category, `RibbonDiagramB.GraphCat C`.  This
category is a ribbon category: rows are braided by crossing them, the dual of a row is the row read
backwards with all directions reversed, and the twist of a row is a full turn of its strands.

## Main definitions

* `Published2.GraphRibbon.braidedCategory`: the braiding.
* `Published2.GraphRibbon.rightRigidCategory`: the duals.
* `Published2.GraphRibbon.ribbonStructure`: the twist.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace Published2.GraphRibbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The **braiding of the category of coloured ribbon graphs**.  For two rows of signed colours `X`
and `Y` it is the ribbon graph `X ⊗ Y ⟶ Y ⊗ X` without coupons in which the parallel strands of `X`
cross those of `Y` in positive crossings; its inverse is the opposite crossing.

See more: cooke-excision-skein-categories p.6
See more: bbc-spin-modular-categories p.12
Convention: the positive crossing is the one to which a ribbon category gives its braiding as value. -/
instance braidedCategory : BraidedCategory (GraphCat C) where
  braiding X Y :=
    { hom := GraphCat.homMk (crossing X Y)
      inv := GraphCat.homMk (crossingInv X Y)
      hom_inv_id := GraphCat.Hom.sound (IsotopicB.crossing_crossingInv X Y)
      inv_hom_id := GraphCat.Hom.sound (IsotopicB.crossingInv_crossing X Y) }
  braiding_naturality_right X Y Z f := by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    exact GraphCat.Hom.sound (IsotopicB.crossing_naturality (RibbonDiagramB.id X) T)
  braiding_naturality_left f Z := by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    exact GraphCat.Hom.sound (IsotopicB.crossing_naturality T (RibbonDiagramB.id Z))
  hexagon_forward X Y Z := GraphCat.Hom.sound (IsotopicB.hexagon_forward X Y Z)
  hexagon_reverse X Y Z := GraphCat.Hom.sound (IsotopicB.hexagon_reverse X Y Z)

/-- The **duals in the category of coloured ribbon graphs**.  The dual of a row of signed colours is
the row read from right to left with all directions reversed.  The unit `∅ ⟶ X ⊗ X^*` consists of
nested cups, each joining an end of `X` to the same end of the reversed row, and the counit
`X^* ⊗ X ⟶ ∅` consists of nested caps.

See more: cooke-excision-skein-categories p.5
See more: bbc-spin-modular-categories p.12
Convention: the duals are Mathlib's right duals; the duals on the other side are given by the braiding and the twist. -/
instance rightRigidCategory : RightRigidCategory (GraphCat C) where
  rightDual X :=
    { rightDual := dualRow X
      exact :=
        { coevaluation' := GraphCat.homMk (nestedCup X)
          evaluation' := GraphCat.homMk (nestedCap X)
          coevaluation_evaluation' := (Row.dualRowPairing (C := C) X).coevaluation_evaluation'
          evaluation_coevaluation' := (Row.dualRowPairing (C := C) X).evaluation_coevaluation' } }

/-- The **ribbon category of coloured ribbon graphs**: the twist of a row of signed colours is a
full turn of its parallel strands.  With the braiding by crossings of rows and the duals by reversed
rows, it makes the category of `C`-coloured ribbon graphs a ribbon category.

See more: cooke-excision-skein-categories p.6
See more: bbc-spin-modular-categories p.12
Convention: the full turn is the one to which a ribbon category gives its twist as value. -/
def ribbonStructure : TensorCat.RibbonStructure (GraphCat C) where
  twist := NatIso.ofComponents
    (fun X =>
      { hom := GraphCat.homMk (RibbonDiagramB.twist X)
        inv := GraphCat.homMk (twistInv X)
        hom_inv_id := GraphCat.Hom.sound (IsotopicB.twist_twistInv X)
        inv_hom_id := GraphCat.Hom.sound (IsotopicB.twistInv_twist X) })
    fun f => by
      obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
      exact GraphCat.Hom.sound (IsotopicB.twist_naturality T)
  isRibbon := Row.isRibbon (C := C)

end Published2.GraphRibbon
