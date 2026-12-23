/-
The part over BrFus exists.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Composites
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Invariance
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Products
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Values

/-!
# The part over `BrFus`

Over `BrFus` valid 1-cells, good 2-cells and 3-cells with adjointable lifts form components,
compose and are tested at the Segal maps, so they cut a symmetric monoidal part out of the
pointed space.

* `BraidedDualizability.RigidField.partLaws_topSet`: the laws of the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- **The laws of the part over `BrFus`.** -/
theorem partLaws_topSet (hA : IsSymmetricMonoidalComplete A) (hR : R.IsBrFus) :
    PartLaws P hP R (topSet A) where
  valid_congr _ _ h h' := h'.congr h
  good_congr _ _ h h' := h'.congr h
  top_congr := topSet_congr
  valid_comp := isValidCell_comp hR
  good_comp_zero := isGoodCell_comp_zero hR
  good_comp_one := isGoodCell_comp_one hR
  top_comp := topSet_comp hA
  valid_segal := isValidCellAt_of_segal (closed_markedComparison hR)
  good_segal := isGoodCellAt_of_segal (closed_markedComparison hR)
  top_segal := topSet_segal hA
  points_segal := isPointAt_of_segal hP

end BraidedDualizability.RigidField

end
