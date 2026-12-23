import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.SymmetrySentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPasting
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FromGenerators

/-!
# The cusp flips of the unoriented presentation in the presented bicategory

The generators of the unoriented presentation, as 2-morphisms of the presented bicategory, form
elbow cells satisfying the two cusp flips, and their cusps are pastings of cusps and symmetry
cells.

## Main definitions

* `Bord2.Unoriented.presentedCells`: the elbow cells of the generators in the presented
  bicategory.

## Main results

* `Bord2.Unoriented.presentedCells_flip`, `Bord2.Unoriented.presentedCells_flipRev`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

/-- A generator as a 2-morphism of the presented bicategory. -/
abbrev genCell {x y : presentation.Free} {f g : x ⟶ y} (η : Cell f g) : f ⟶ g :=
  Free.ofHom₂ (P := presentation) η

/-- The cusps on the reflected zigzag, in the presented bicategory. -/
abbrev presentedReflected : CellPair (zigzagSnd evHom coevHom) (𝟙 point) :=
  ⟨(leftUnitor point).inv ◁ (tensorHom₂ (genCell .coevTwist) (𝟙 (𝟙 point))) ▷ _ ≫
      (leftUnitor point).inv ◁ _ ◁ (associator point point point).hom ◁
        tensorHom₂ (𝟙 (𝟙 point)) (genCell .evTwist) ▷ _ ≫
      (zigzagFlip evHom coevHom).hom ≫ genCell .cuspDeath,
    genCell .cuspBirth ≫ (zigzagFlip evHom coevHom).inv ≫
      (leftUnitor point).inv ◁ _ ◁ (associator point point point).hom ◁
        tensorHom₂ (𝟙 (𝟙 point)) (genCell .evUntwist) ▷ _ ≫
      (leftUnitor point).inv ◁ (tensorHom₂ (genCell .coevUntwist) (𝟙 (𝟙 point))) ▷ _⟩

/-- The elbow cells of the generators. -/
abbrev presentedCells : ElbowCells point point evHom coevHom evHom coevHom where
  saddle := ⟨genCell .saddle, genCell .saddle'⟩
  saddle' := ⟨genCell .saddle, genCell .saddle'⟩
  cup := genCell .cup
  cap := genCell .cap
  cuspFst := ⟨genCell .cuspDeath, genCell .cuspBirth⟩
  cuspSnd := presentedReflected
  cuspFst' := presentedReflected
  cuspSnd' := ⟨genCell .cuspDeath, genCell .cuspBirth⟩
  cup' := genCell .cup
  cap' := genCell .cap

/-- The relations hold between the cells read in the presented bicategory. -/
theorem presented_eq {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : Relation η θ) :
    toPresented (R := fun η θ => Relation η θ) η = toPresented θ :=
  toPresented_eq h

/-- The cusp flip holds in the presented bicategory. -/
theorem presentedCells_flip :
    presentedCells.flipCuspSaddle = presentedCells.flipSaddleCusp :=
  presented_eq (.cuspFlip .flip)

/-- The reversed cusp flip holds in the presented bicategory. -/
theorem presentedCells_flipRev :
    presentedCells.flipCuspSaddleRev = presentedCells.flipSaddleCuspRev :=
  presented_eq (.cuspFlip .flipRev)

/-- The reflection of the zigzag is a pasting of coherence cells. -/
theorem isPastingIso_zigzagFlip : IsPastingIso twists (zigzagFlip evHom coevHom) :=
  let e := Free.ofHom (P := twistPresentation) (a := .tensor ptWord ptWord) Elbow.ev
  let c := Free.ofHom (P := twistPresentation) (b := .tensor ptWord ptWord) Elbow.coev
  let i := zigzagFlip (a := (⟨ptWord⟩ : TwistFree)) (b := ⟨ptWord⟩) e c
  ⟨isPastingOf_includeCell (P := presentation) (p := twists) (a := point) (b := point) i.hom,
    isPastingOf_includeCell (P := presentation) (p := twists) (a := point) (b := point) i.inv⟩

/-- The cusps of both zigzags are pastings. -/
theorem isPastingOf_cusps :
    (IsPastingOf twists presentedCells.cuspFst.hom ∧
      IsPastingOf twists presentedCells.cuspFst.inv) ∧
      IsPastingOf twists presentedCells.cuspFst'.hom ∧
        IsPastingOf twists presentedCells.cuspFst'.inv :=
  ⟨⟨.of .cuspDeath, .of .cuspBirth⟩,
    IsPastingOf.comp ((((IsPastingOf.of .coevTwist).tensor (.id _)).whiskerRight _).whiskerLeft _)
      (IsPastingOf.comp
        ((((((IsPastingOf.id _).tensor (.of .evTwist)).whiskerRight _).whiskerLeft
          _).whiskerLeft _).whiskerLeft _)
        (isPastingIso_zigzagFlip.hom.comp (.of .cuspDeath))),
    (IsPastingOf.of .cuspBirth).comp (isPastingIso_zigzagFlip.inv.comp
      (IsPastingOf.comp
        ((((((IsPastingOf.id _).tensor (.of .evUntwist)).whiskerRight _).whiskerLeft
          _).whiskerLeft _).whiskerLeft _)
        ((((IsPastingOf.of .coevUntwist).tensor (.id _)).whiskerRight _).whiskerLeft _)))⟩

end Canon.Bord2.Unoriented
