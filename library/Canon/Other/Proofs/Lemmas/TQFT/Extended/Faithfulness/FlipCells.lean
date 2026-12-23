import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CuspSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FromGenerators

/-!
# The cusp flips in the presented bicategory

The generators of the oriented presentation, as 2-morphisms of the presented bicategory, form
elbow cells satisfying the two cusp flips at the positive point.

## Main definitions

* `Bord2.Oriented.presentedCells`: the elbow cells of the generators in the presented bicategory.

## Main results

* `Bord2.Oriented.presentedCells_flip`, `Bord2.Oriented.presentedCells_flipRev`.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

/-- A generator as a 2-morphism of the presented bicategory. -/
abbrev genCell {x y : presentation.Free} {f g : x ⟶ y} (η : Cell f g) : f ⟶ g :=
  Free.ofHom₂ (P := presentation) η

/-- The elbow cells of the generators, with the positive point first. -/
abbrev presentedCells : ElbowCells posPt negPt evHom coevHom (braiding negPt posPt ≫ evHom)
    (coevHom ≫ braiding posPt negPt) :=
  ElbowCells.ofFirst ⟨genCell .saddle, genCell .saddle'⟩ (genCell .circleBirth)
      (genCell .circleDeath)
    ⟨genCell .cuspPlusDeath, genCell .cuspPlusBirth⟩
    ⟨genCell .cuspMinusDeath, genCell .cuspMinusBirth⟩

/-- The relations hold between the cells read in the presented bicategory. -/
theorem presented_eq {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Relation η θ) :
    toPresented (R := fun η θ => Relation η θ) η = toPresented θ :=
  toPresented_eq h

/-- The cusp flip at the positive point holds in the presented bicategory. -/
theorem presentedCells_flip :
    presentedCells.flipCuspSaddle = presentedCells.flipSaddleCusp :=
  presented_eq (.cuspFlip .flip)

/-- The reversed cusp flip at the positive point holds in the presented bicategory. -/
theorem presentedCells_flipRev :
    presentedCells.flipCuspSaddleRev = presentedCells.flipSaddleCuspRev :=
  presented_eq (.cuspFlip .flipRev)

end Canon.Bord2.Oriented
