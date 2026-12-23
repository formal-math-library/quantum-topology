/-
The duality of a signed colour with the opposite signed colour.
-/
import Canon.Published3.Ribbon.TwistedDuality
import Canon.RibbonDiagram.Basic

/-!
# The dualities of a ribbon category, by signs

An object `V` of a ribbon category has a dual on either side: one duality is part of the category,
and the other one is made of it by the braiding and the twist.  A colour `V` with a sign stands for
`V` or for the dual of `V`, and the two dualities pair it with the same colour of opposite sign.
The functor of Reshetikhin and Turaev sends the cups and the caps of a ribbon graph to them.

## Main definition

* `Published2.SignedPairing.pairing r x`: the duality of the signed colour `x` with its opposite.
-/

open CategoryTheory MonoidalCategory

namespace Published2.SignedPairing

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The **duality of a signed colour** of a ribbon category with the same colour of opposite sign.
The colour `V` with the sign `+` stands for the object `V`, and with the sign `-` for its dual `V*`.

* For `(V, +)` the duality consists of the coevaluation `b_V : 𝟙 ⟶ V ⊗ V*` and the evaluation
  `d_V : V* ⊗ V ⟶ 𝟙` of `V`.
* For `(V, -)` it consists of the morphisms `b'_V : 𝟙 ⟶ V* ⊗ V` and `d'_V : V ⊗ V* ⟶ 𝟙` on the other
  side, which are `b_V` and `d_V` composed with the braiding of `V` and `V*` and with the twist of
  `V`.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: the sign `+` is `true`, and `V*` is Mathlib's right dual. -/
@[instance_reducible]
def pairing (r : TensorCat.RibbonStructure C) : (x : C × Bool) →
    ExactPairing (RibbonDiagramB.signedObj x) (RibbonDiagramB.signedObj (x.1, !x.2))
  | (V, true) =>
    { coevaluation' := η_ V Vᘁ
      evaluation' := ε_ V Vᘁ
      coevaluation_evaluation' := ExactPairing.coevaluation_evaluation V Vᘁ
      evaluation_coevaluation' := ExactPairing.evaluation_coevaluation V Vᘁ }
  | (V, false) => Published3.twistedDuality r V

end Published2.SignedPairing
