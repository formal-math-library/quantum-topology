/-
The unitors of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.HomotopyTwoCategory
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Unitors
import Canon.Lemmas.StatementNotions.Tricategory.ConstantUnit
import Canon.StatementNotions.PseudonaturalEquivalence

/-!
# The unitors of the tricategory of a dicategory object

In the tricategory of a dicategory object identities are absorbed by composition up to equivalence,
naturally in 2- and 3-morphisms.

## Main definitions

* `StatementNotions.HomBicategory.identity C a`: the identity of a 0-cell, as a pseudofunctor out of
  the terminal bicategory.
* `StatementNotions.HomBicategory.leftUnitor C a b`, `StatementNotions.HomBicategory.rightUnitor C a b`:
  the unitors, on the 1-morphisms from `a` to `b`.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) (a b : ZeroCell C)

/-- The identity of a 0-cell, as a pseudofunctor out of the terminal bicategory. -/
abbrev identity : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ HomBicategory C a a :=
  Pseudofunctor.constPt (idOne C a)

/-- The transformation from composition with an identity on the left that absorbs it. -/
def leftUnitorTrans :
    AlgebraicTricategory.idComp (composition C) (identity C) a b ⟶
      Pseudofunctor.id (HomBicategory C a b) where
  app D := leftOne D
  naturality h := whiskerRightIso (idBeside _ h) _ ≪≫ passLeft h
  naturality_naturality f := leftOne_naturality f
  naturality_id D := ((congrArg _ (whiskerLeft_id _ _)).trans (Category.comp_id _)).trans <| by
    rw [throughLeft_mapId, sectR_comp_composition_mapId]
    exact leftOne_id D
  naturality_comp h k :=
    ((congrArg _ (whiskerLeft_id _ _)).trans (Category.comp_id _)).trans <| by
      rw [throughLeft_mapComp]
      exact leftOne_comp h k

/-- The transformation from composition with an identity on the right that absorbs it. -/
def rightUnitorTrans :
    AlgebraicTricategory.compId (composition C) (identity C) a b ⟶
      Pseudofunctor.id (HomBicategory C a b) where
  app D := rightOne D
  naturality h := whiskerRightIso (besideId h _) _ ≪≫ passRight h
  naturality_naturality f := rightOne_naturality f
  naturality_id D := ((congrArg _ (whiskerLeft_id _ _)).trans (Category.comp_id _)).trans <| by
    rw [throughRight_mapId, sectL_comp_composition_mapId]
    exact rightOne_id D
  naturality_comp h k :=
    ((congrArg _ (whiskerLeft_id _ _)).trans (Category.comp_id _)).trans <| by
      rw [throughRight_mapComp]
      exact rightOne_comp h k

/-- The left unitor of the tricategory of a dicategory object `C`, an adjoint equivalence that
absorbs an identity before the 1-morphisms from `a` to `b`. Its components are the left identity
cells.

See more: bdh-conformal-nets-iv p.5
Convention: composites are in diagrammatic order, so the identity of `a` is on the left. -/
def leftUnitor :
    AlgebraicTricategory.idComp (composition C) (identity C) a b ≌
      Pseudofunctor.id (HomBicategory C a b) :=
  equivalenceOfTrans (leftUnitorTrans C a b) fun D => exists_equivalence_of_isIso (leftOne D)

/-- The right unitor of the tricategory of a dicategory object `C`, an adjoint equivalence that
absorbs an identity after the 1-morphisms from `a` to `b`. Its components are the right identity
cells.

See more: bdh-conformal-nets-iv p.5
Convention: composites are in diagrammatic order, so the identity of `b` is on the right. -/
def rightUnitor :
    AlgebraicTricategory.compId (composition C) (identity C) a b ≌
      Pseudofunctor.id (HomBicategory C a b) :=
  equivalenceOfTrans (rightUnitorTrans C a b) fun D => exists_equivalence_of_isIso (rightOne D)

end StatementNotions.HomBicategory
