import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# Restrictions of complexes to a closed substack

Let `i` be the inclusion of the closed complement of an open substack. A complex has restrictions
`i^*` and `i^!` to the complement. Their direct images are complexes on the whole stack.

## Main definitions

* `WebsterWilliamson.Charts.closedPart F R U`: the functors `i_* i^*` and `i_* i^!`.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.Charts

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

/-- The restrictions of a complex to the closed complement of an open substack, as complexes on the
whole stack. Let `i` be the inclusion of the complement. For `true`, these are the derived sections
with support in the complement, `i_* i^!`, and for `false` the complex `i_* i^*`. -/
def closedPart : Bool → DerivedCategory.Plus (WeilSheaf S F R) ⥤
    DerivedCategory.Plus (WeilSheaf S F R)
  | true => (kernel (restrictionAdjunction F R U).unit).rightDerivedFunctorPlus
  | false => (cokernel (extensionByZeroAdjunction F R U).counit).rightDerivedFunctorPlus

end WebsterWilliamson.Charts
