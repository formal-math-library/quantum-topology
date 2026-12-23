/-
The associator of the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Associator
import Canon.StatementNotions.PseudonaturalEquivalence

/-!
# The associator of the tricategory of a dicategory object

In the tricategory of a dicategory object composition is associative up to equivalence, naturally in
2- and 3-morphisms.

## Main definitions

* `StatementNotions.HomBicategory.associator C a b c d`: the associator, on the 1-morphisms from `a`
  to `b`, from `b` to `c` and from `c` to `d`.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K) (a b c d : ZeroCell C)

/-- The transformation that moves the brackets of a threefold composite. -/
def associatorTrans :
    assocSource (composition C) a b c d ⟶ assocTarget (composition C) a b c d where
  app X := assocOne X.1.1 X.1.2 X.2
  naturality f := assocSquare f.1.1 f.1.2 f.2
  naturality_naturality x := assocSquare_naturality x.1.1 x.1.2 x.2
  naturality_id X := assocSquare_id X.1.1 X.1.2 X.2
  naturality_comp f g := assocSquare_comp f.1.1 g.1.1 f.1.2 g.1.2 f.2 g.2

/-- The associator of the tricategory of a dicategory object `C`, on the 1-morphisms from `a` to
`b`, from `b` to `c` and from `c` to `d`. Its components are the 2-morphisms that the associator of
1-cells gives.

See more: bdh-conformal-nets-iv p.5 -/
def associator : assocSource (composition C) a b c d ≌ assocTarget (composition C) a b c d :=
  equivalenceOfTrans (associatorTrans C a b c d) fun X =>
    exists_equivalence_of_isIso (assocOne X.1.1 X.1.2 X.2)

end StatementNotions.HomBicategory
