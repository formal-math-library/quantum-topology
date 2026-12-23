import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.TensorCat.RibbonStructure

/-!
# The left duality of a ribbon category

In a ribbon category the braiding and the twist turn the dual `X^*` of an object `X` into a dual of
`X` on the other side.

## Main definitions

* `Published3.twistedDuality r X`: the exact pairing of `X^*` and `X` in the ribbon category given
  by the ribbon structure `r`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3

/-- The left duality of an object `X` of a ribbon category with braiding `c` and twist `θ`. The dual
`X^*` of `X` comes with a coevaluation `b : 𝟙 ⟶ X ⊗ X^*` and an evaluation `d : X^* ⊗ X ⟶ 𝟙`, and it
is a dual of `X` on the other side as well, with the coevaluation and the evaluation

* `b' = (id ⊗ θ_X) ∘ c_{X,X^*} ∘ b : 𝟙 ⟶ X^* ⊗ X`,
* `d' = d ∘ c_{X,X^*} ∘ (θ_X ⊗ id) : X ⊗ X^* ⟶ 𝟙`.

See more: frs-tft-construction-rcft p.15
See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: left and right are those of the first source; the second one, with the formulas for `b'` and `d'`, exchanges the two words. -/
@[instance_reducible]
def twistedDuality {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (r : TensorCat.RibbonStructure C) (X : C) : ExactPairing Xᘁ X where
  coevaluation' := ModifiedTrace.twistedCoevaluation r.twist X
  evaluation' := ModifiedTrace.twistedEvaluation r.twist X
  coevaluation_evaluation' := by
    rw [ModifiedTrace.twistedCoevaluation_eq_coevaluation r.isRibbon]
    exact (TensorCat.twistedPairing r.twist X).coevaluation_evaluation'
  evaluation_coevaluation' := by
    rw [ModifiedTrace.twistedCoevaluation_eq_coevaluation r.isRibbon]
    exact (TensorCat.twistedPairing r.twist X).evaluation_coevaluation'

end Published3
