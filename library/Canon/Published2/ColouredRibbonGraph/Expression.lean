/-
Elementary ribbon graphs as expressions in the structure of a ribbon category.
-/
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Published2.RibbonSlices.Slice

/-!
# Elementary ribbon graphs as expressions

The category of coloured ribbon graphs is generated, as a ribbon category, by its colours and its
coupons.  So each elementary ribbon graph is an expression in crossings, full twists, coupons and
the minima and maxima of one kind: those in which the strand is directed upwards on its left side
below and on its right side above.  The minima and maxima of the other kind come from the twist.

## Main definitions

* `Published2.ColouredRibbonGraph.expression p`: the expression of the elementary ribbon graph `p`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.ColouredRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The expression of an elementary ribbon graph in the structure morphisms of the ribbon category
of coloured ribbon graphs: the braiding `c`, the twist `θ`, the coevaluations `b_X : ∅ ⟶ X ⊗ X^*`
and evaluations `d_X : X^* ⊗ X ⟶ ∅`, and the coupons.

* A crossing is the braiding when the strand that runs to the right is in front, and otherwise the
  inverse of the braiding of the strands in the other order.
* The minimum `∅ ⟶ X ⊗ X^*` is `b_X` and the maximum `X^* ⊗ X ⟶ ∅` is `d_X`.
* The minimum `∅ ⟶ X^* ⊗ X` is `b'_X = (id ⊗ θ_X) ∘ c_{X,X^*} ∘ b_X`, and the maximum `X ⊗ X^* ⟶ ∅`
  is `d'_X = d_X ∘ c_{X,X^*} ∘ (θ_X ⊗ id)`.
* A coupon is itself.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
See more: bbc-spin-modular-categories p.12
Convention: a strand of colour `X` that runs upwards is the object `X`, one that runs downwards its dual `X^*`; rows are bracketed to the right. -/
def expression : {l m : List (C × Bool)} → Published2.RibbonSlices.Piece C l m →
    RibbonDiagramB C (RibbonDiagramB.listRow l) (RibbonDiagramB.listRow m)
  | _, _, .crossing x y true => .crossing (.of x) (.of y)
  | _, _, .crossing x y false => .crossingInv (.of y) (.of x)
  | _, _, .cup X true => .cup X
  | _, _, .cup X false =>
    (RibbonDiagramB.cup X).comp ((RibbonDiagramB.crossing (.of (X, true)) (.of (X, false))).comp
      ((RibbonDiagramB.id (.of (X, false))).tensor (.twist (.of (X, true)))))
  | _, _, .cap X false => .cap X
  | _, _, .cap X true =>
    ((RibbonDiagramB.twist (.of (X, true))).tensor (.id (.of (X, false)))).comp
      ((RibbonDiagramB.crossing (.of (X, true)) (.of (X, false))).comp (.cap X))
  | _, _, .coupon f => .coupon _ _ (eqToHom (RibbonDiagramB.obj_listRow _) ≫ f ≫
      eqToHom (RibbonDiagramB.obj_listRow _).symm)

end Published2.ColouredRibbonGraph
