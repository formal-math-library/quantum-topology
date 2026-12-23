import Canon.TensorCat.Pivotal

/-!
# The right evaluation and coevaluation of a pivotal category

In a pivotal category the dual `Xᘁ` of an object `X` is a dual on both sides. The rigid structure
gives the evaluation `Xᘁ ⊗ X ⟶ 𝟙` and the coevaluation `𝟙 ⟶ X ⊗ Xᘁ`; the pivotal isomorphism
`X ≅ Xᘁᘁ` turns those of the object `Xᘁ` into a pairing with the tensor factors in the other
order.

## Main definitions

* `Published3.rightEvaluation X : X ⊗ Xᘁ ⟶ 𝟙_ C`
* `Published3.rightCoevaluation X : 𝟙_ C ⟶ Xᘁ ⊗ X`
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The right evaluation `X ⊗ X* ⟶ 𝟙` of an object `X` of a pivotal category: the pivotal
isomorphism `X ≅ X**` on the left factor, followed by the evaluation `X** ⊗ X* ⟶ 𝟙` of the dual
object `X*`.

See more: bbrp-algebraic-presentation-4 p.13
Convention: the dual `X*` with its evaluation `X* ⊗ X ⟶ 𝟙`, the source's left dual, is Mathlib's right dual. -/
def rightEvaluation (X : C) : X ⊗ (Xᘁ : C) ⟶ 𝟙_ C :=
  (pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

/-- The right coevaluation `𝟙 ⟶ X* ⊗ X` of an object `X` of a pivotal category: the coevaluation
`𝟙 ⟶ X* ⊗ X**` of the dual object `X*`, followed by the inverse of the pivotal isomorphism
`X ≅ X**` on the right factor.

See more: bbrp-algebraic-presentation-4 p.13
Convention: the dual `X*` with its coevaluation `𝟙 ⟶ X ⊗ X*`, the source's left dual, is Mathlib's right dual. -/
def rightCoevaluation (X : C) : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv

end Published3
