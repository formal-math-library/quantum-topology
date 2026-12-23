import Canon.TensorCat.Pivotal

/-!
# The left and right quantum traces of an endomorphism, in Müger's naming

In a pivotal category an endomorphism `s` of an object `X` has two traces in `End 𝟙`, one for
each side on which the strand of `X` can be closed. Müger calls left trace the one that runs
through `X ⊗ X̄`, with `s` on the left factor, and right trace the one that runs through `X̄ ⊗ X`,
with `s` on the right factor.

## Main definitions

* `CategoryTheory.PivotalCategoryB.quantumTraces s`: the pair `(tr_L s, tr_R s)`.

Barrett and Westbury name the two traces the other way round: the first component is
`PivotalCategoryB.rightTrace s` and the second is `PivotalCategoryB.leftTrace s`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The **left and right quantum traces** `(tr_L s, tr_R s)` of an endomorphism `s` of an object
`X` of a pivotal category, both endomorphisms of the unit object.

* The left trace is the composite `𝟙 ⟶ X ⊗ Xᘁ ⟶ X ⊗ Xᘁ ⟶ 𝟙`: the coevaluation of `X`, then `s`
  on the left factor, then the morphism `X ⊗ Xᘁ ⟶ 𝟙` that applies the pivotal isomorphism
  `X ≅ Xᘁᘁ` on the left factor and evaluates `Xᘁᘁ ⊗ Xᘁ`.
* The right trace is the composite `𝟙 ⟶ Xᘁ ⊗ X ⟶ Xᘁ ⊗ X ⟶ 𝟙`: the morphism `𝟙 ⟶ Xᘁ ⊗ X` that is
  the coevaluation of `Xᘁ` followed by the inverse pivotal isomorphism `Xᘁᘁ ≅ X` on the right
  factor, then `s` on the right factor, then the evaluation of `Xᘁ ⊗ X`.

Convention: the dual `X̄` is Mathlib's right dual `Xᘁ`; the strict duality with `X̄̄ = X` is
relaxed to a pivotal isomorphism `X ≅ Xᘁᘁ`, so that `ε(X)` is the coevaluation of `X`, `ε̄(X)` is
the evaluation of `Xᘁᘁ ⊗ Xᘁ` after the pivotal isomorphism, `ε(X̄)` is the coevaluation of `Xᘁ`
followed by the inverse pivotal isomorphism, and `ε̄(X̄)` is the evaluation of `Xᘁ ⊗ X`. The names
left and right are Müger's; they are opposite to those of Barrett and Westbury.

See more: muger-subfactors-categories-i p.9
See more: muger-subfactors-categories-i p.8
See more: barrett-westbury-pl-invariants p.5 -/
def quantumTraces {X : C} (s : X ⟶ X) : (𝟙_ C ⟶ 𝟙_ C) × (𝟙_ C ⟶ 𝟙_ C) :=
  (η_ X (Xᘁ : C) ≫ s ▷ (Xᘁ : C) ≫ (pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C),
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv ≫ (Xᘁ : C) ◁ s ≫ ε_ X (Xᘁ : C))

end PivotalCategoryB

end CategoryTheory
