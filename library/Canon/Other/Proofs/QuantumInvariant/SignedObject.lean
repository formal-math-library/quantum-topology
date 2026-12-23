import Canon.Other.Proofs.Category.Ribbon
import Canon.Other.Proofs.Category.TensorList

/-!
# Signed objects and the second duality of a ribbon category

A point coloured by `X` and oriented upwards stands for `X`, oriented downwards for `Xᘁ`. Besides
Mathlib's pair `η_ X Xᘁ`, `ε_ X Xᘁ`, a ribbon category has the evaluation and coevaluation of the
opposite orientation, built from the braiding and the twist.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object that a point coloured by `X` stands for: `X` with the positive direction (`true`),
`Xᘁ` with the negative one (`false`). -/
def signedObject (p : C × Bool) : C :=
  bif p.2 then p.1 else p.1ᘁ

@[simp]
theorem signedObject_true (X : C) : signedObject (X, true) = X := rfl

@[simp]
theorem signedObject_false (X : C) : signedObject (X, false) = Xᘁ := rfl

namespace RibbonCategory

variable [BraidedCategory C] [RibbonCategory C]

/-- The evaluation of the opposite orientation, `X ⊗ Xᘁ ⟶ 𝟙_ C`: twist `X`, braid it past `Xᘁ`
and evaluate. -/
def leftEvaluation (X : C) : X ⊗ Xᘁ ⟶ 𝟙_ C :=
  (twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

/-- The coevaluation of the opposite orientation, `𝟙_ C ⟶ Xᘁ ⊗ X`: coevaluate, braid `X` past
`Xᘁ` and twist it. -/
def leftCoevaluation (X : C) : 𝟙_ C ⟶ Xᘁ ⊗ X :=
  η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ (twist X).hom

end RibbonCategory

end Canon
