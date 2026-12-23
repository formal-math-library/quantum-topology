/-
Tests for the expressions of elementary ribbon graphs.
-/
import Canon.Lemmas.Links2.RibbonSlices.Drawings
import Canon.ModifiedTrace
import Canon.Published2.ColouredRibbonGraph.Expression

/-!
# Tests for expressions of elementary ribbon graphs

* In a ribbon category, the values of the expressions under the functor of Reshetikhin and Turaev
  are the braiding and its inverse, the evaluations and coevaluations of the two sides and the
  colours of the coupons.
* The drawings of the expressions of crossings, of the minima and maxima of the first kind and of
  coupons are these elementary ribbon graphs.
-/

namespace Published2.ColouredRibbonGraph.ExpressionSanity

open CategoryTheory MonoidalCategory RibbonDiagramB Published2.RibbonSlices

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Values

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Value. A crossing in which the strand that runs to the right is in front is the braiding. -/
theorem eval_crossing_true (x y : C × Bool) :
    eval θ (expression (.crossing x y true)) = (β_ (signedObj x) (signedObj y)).hom :=
  rfl

/-- Value. The opposite crossing is the inverse of the braiding of the strands in the other
order. -/
theorem eval_crossing_false (x y : C × Bool) :
    eval θ (expression (.crossing x y false)) = (β_ (signedObj y) (signedObj x)).inv :=
  rfl

/-- Value. The minimum directed upwards on its left side is the coevaluation. -/
theorem eval_cup_true (X : C) : eval θ (expression (.cup X true)) = η_ X Xᘁ :=
  rfl

/-- Value. The minimum directed upwards on its right side is the coevaluation on the other side. -/
theorem eval_cup_false (X : C) :
    eval θ (expression (.cup X false)) = ModifiedTrace.twistedCoevaluation θ X :=
  congrArg (fun f => η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ f) (id_tensorHom _ _)

/-- Value. The maximum directed upwards on its right side is the evaluation. -/
theorem eval_cap_false (X : C) : eval θ (expression (.cap X false)) = ε_ X Xᘁ :=
  rfl

/-- Value. The maximum directed upwards on its left side is the evaluation on the other side. -/
theorem eval_cap_true (X : C) :
    eval θ (expression (.cap X true)) = ModifiedTrace.twistedEvaluation θ X :=
  congrArg (fun f => f ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) (tensorHom_id _ _)

/-- Value. A coupon is its colour. -/
theorem eval_coupon {l m : List (C × Bool)} (f : RibbonGraphB.tensorList (l.map signedObj) ⟶
    RibbonGraphB.tensorList (m.map signedObj)) :
    Arrow.mk (eval θ (expression (.coupon f))) = Arrow.mk f := by
  show Arrow.mk (eqToHom (obj_listRow l) ≫ f ≫ eqToHom (obj_listRow m).symm) = _
  generalize_proofs h h'
  revert h h' f
  generalize obj (listRow l) = A
  generalize obj (listRow m) = B
  rintro f rfl rfl
  simp

end Values

/-- Test. The drawing of the expression of a crossing is this crossing. -/
theorem isPiece_crossing (x y : C × Bool) (front : Bool) :
    IsPiece (expression (.crossing x y front)).figure 0 1 (.crossing x y front) := by
  cases front
  · exact isPiece_figure_crossingInv y x
  · exact isPiece_figure_crossing x y

/-- Test. The drawing of the expression of a minimum directed upwards on its left side is this
minimum. -/
theorem isPiece_cup (X : C) : IsPiece (expression (.cup X true)).figure 0 1 (.cup X true) :=
  isPiece_figure_cup X

/-- Test. The drawing of the expression of a maximum directed upwards on its right side is this
maximum. -/
theorem isPiece_cap (X : C) : IsPiece (expression (.cap X false)).figure 0 1 (.cap X false) :=
  isPiece_figure_cap X

end Published2.ColouredRibbonGraph.ExpressionSanity
