import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenSubsite
import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Canon.StatementNotions.WebsterWilliamson.OpenPart
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Extensions of sheaves from an open substack

Let `j` be the inclusion of an open substack of a quotient stack. A sheaf has a restriction `j^*` to
the open substack, and a sheaf on the open substack has a direct image `j_*` and an extension by
zero `j_!`.

## Main definitions

* `WebsterWilliamson.Charts.openSubstack F U`: the charts of the open substack.
* `WebsterWilliamson.Charts.restriction`, `directImage`, `extensionByZero`: the functors `j^*`,
  `j_*` and `j_!`.
* `WebsterWilliamson.Charts.extension F R U`: the derived functors of `j_* j^*` and `j_! j^*`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Charts

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

/-- The charts of an open substack. -/
def openSubstack : ObjectProperty (Chart S F) :=
  fun p ↦ p.point ∈ U.1 p.ring

theorem openSubstack_of_hom ⦃p q : Chart S F⦄ (f : p ⟶ q) (h : openSubstack F U q) :
    openSubstack F U p :=
  ((U.1 _).smul_mem_iff' f.translation).1 (f.translation_smul ▸ OpenPart.map f.algHom h)

instance : (openSubstack F U).ι.LocallyCoverDense (etaleTopology S F) :=
  locallyCoverDense_ι (openSubstack_of_hom F U) _

/-- The étale topology on the charts of the open substack. -/
abbrev openTopology : GrothendieckTopology (openSubstack F U).FullSubcategory :=
  (openSubstack F U).ι.restrictedTopology (etaleTopology S F)

instance : (openSubstack F U).ι.IsContinuous (openTopology F U) (etaleTopology S F) :=
  isContinuous_ι (openSubstack_of_hom F U) _

/-- The restriction `j^*` of sheaves to an open substack. -/
def restriction : WeilSheaf S F R ⥤ Sheaf (openTopology F U) (ModuleCat.{0} R) :=
  (openSubstack F U).ι.sheafPushforwardContinuous _ _ _

/-- The direct image `j_*` of sheaves on an open substack. -/
def directImage : Sheaf (openTopology F U) (ModuleCat.{0} R) ⥤ WeilSheaf S F R :=
  (openSubstack F U).ι.sheafPushforwardCocontinuous _ _ _

/-- The extension by zero `j_!` of sheaves on an open substack. -/
def extensionByZero : Sheaf (openTopology F U) (ModuleCat.{0} R) ⥤ WeilSheaf S F R :=
  (openSubstack F U).ι.sheafPullback _ _ _

/-- Restriction is left adjoint to the direct image. -/
def restrictionAdjunction : restriction F R U ⊣ directImage F R U :=
  (openSubstack F U).ι.sheafAdjunctionCocontinuous _ _ _

/-- Extension by zero is left adjoint to restriction. -/
def extensionByZeroAdjunction : extensionByZero F R U ⊣ restriction F R U :=
  (openSubstack F U).ι.sheafAdjunctionContinuous _ _ _

instance : (restriction F R U).Additive where

instance : (directImage F R U).Additive := (restrictionAdjunction F R U).right_adjoint_additive

instance : (extensionByZero F R U).Additive :=
  (extensionByZeroAdjunction F R U).left_adjoint_additive

/-- The extensions of the restriction of a complex to an open substack: the derived direct image
`j_* j^*` for `true`, and the extension by zero `j_! j^*` for `false`. -/
def extension : Bool → DerivedCategory.Plus (WeilSheaf S F R) ⥤
    DerivedCategory.Plus (WeilSheaf S F R)
  | true => (restriction F R U ⋙ directImage F R U).rightDerivedFunctorPlus
  | false => (restriction F R U ⋙ extensionByZero F R U).rightDerivedFunctorPlus

end WebsterWilliamson.Charts
