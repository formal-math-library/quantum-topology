/-
The duality of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.NestedArcs
import Canon.Lemmas.Links3.Tangle.RibbonGraph
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The duality of the category of coloured ribbon graphs

Every row of ends has a dual, the ends in the opposite order and with the opposite directions, and
nested cups and caps are the duality morphisms.  The dual row is a dual on both sides.

## Main definitions

* `RibbonGraphCat.dual X`: the dual of the row `X`.
* `RibbonGraphCat.exactPairing X`: the dual row is a dual of `X` on the right.
* `RibbonGraphCat.exactPairingDual X`: the dual row is a dual of `X` on the left.
* `RibbonGraphCat.rightRigidCategory`: the category of coloured ribbon graphs has duals.
-/

universe u v

namespace Published3.RibbonGraphCat

open CategoryTheory MonoidalCategory

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The dual of a row of ends: the ends in the opposite order, with the opposite directions. -/
def dual (X : RibbonGraphCat bot top) : RibbonGraphCat bot top :=
  ⟨dualEnds X.ends⟩

/-- The dual row is a dual of the row `X` in the category of coloured ribbon graphs.  The
coevaluation `𝟙 ⟶ X ⊗ X^*` is given by nested cups and the evaluation `X^* ⊗ X ⟶ 𝟙` by nested caps;
both zigzags are straightened by an isotopy.

See more: habiro-bottom-tangles p.16 -/
abbrev exactPairing (X : RibbonGraphCat bot top) : ExactPairing X (dual X) where
  coevaluation' := homMk (SlicedTangle.nestedCups X.ends)
  evaluation' := homMk (SlicedTangle.nestedCaps X.ends)
  coevaluation_evaluation' := homMk_eq_of_wordEquivalent
    ((wordEquivalent_zigzag_right X.ends).mono fun _ _ h => .inl h) (List.append_nil _).symm rfl
  evaluation_coevaluation' := homMk_eq_of_wordEquivalent
    ((wordEquivalent_zigzag_left X.ends).mono fun _ _ h => .inl h) rfl (List.append_nil _).symm

/-- The dual row is a dual of the row `X` on the other side as well: `X` is a dual of `X^*`.  The
coevaluation `𝟙 ⟶ X^* ⊗ X` and the evaluation `X ⊗ X^* ⟶ 𝟙` are the nested cups and the nested caps
of the dual row, whose dual is `X` again.

See more: habiro-bottom-tangles p.16 -/
abbrev exactPairingDual (X : RibbonGraphCat bot top) : ExactPairing (dual X) X where
  coevaluation' := homMk ((SlicedTangle.nestedCups (dualEnds X.ends)).copy rfl
    (congrArg (dualEnds X.ends ++ ·) (dualEnds_dualEnds X.ends)))
  evaluation' := homMk ((SlicedTangle.nestedCaps (dualEnds X.ends)).copy
    (congrArg (· ++ dualEnds X.ends) (dualEnds_dualEnds X.ends)) rfl)
  coevaluation_evaluation' := by
    have h := wordEquivalent_zigzag_right (bot := bot) (top := top) (dualEnds X.ends)
    rw [dualEnds_dualEnds] at h
    exact homMk_eq_of_wordEquivalent (h.mono fun _ _ h => .inl h) (List.append_nil _).symm rfl
  evaluation_coevaluation' := homMk_eq_of_wordEquivalent
    ((wordEquivalent_zigzag_left (dualEnds X.ends)).mono fun _ _ h => .inl h) rfl
    (List.append_nil _).symm

/-- The category of coloured ribbon graphs has duals: the dual of a row is its dual row. -/
instance rightRigidCategory : RightRigidCategory (RibbonGraphCat bot top) where
  rightDual X := { rightDual := dual X, exact := exactPairing X }

end Published3.RibbonGraphCat
