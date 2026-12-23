/-
Composition in the tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Whiskers
import Canon.Lemmas.StatementNotions.Interchange
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Composition in a dicategory object

In the tricategory of a dicategory object composition is a pseudofunctor on pairs of morphisms.

## Main definitions

* `StatementNotions.HomBicategory.composition C a b c`: composition from `a` to `c` through `b`.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K)

/-- Composition in the tricategory of a dicategory object, from `a` to `c` through `b`, as a
pseudofunctor. Of two 2-morphisms side by side the left one comes first, with the interchange to
compare composites.

See more: bdh-conformal-nets-iv p.5
Convention: of two 2-morphisms side by side the left one comes first; the other order gives an isomorphic composite. -/
def composition (a b c : ZeroCell C) :
    HomBicategory C a b × HomBicategory C b c ⥤ᵖ HomBicategory C a c where
  obj X := hcomp X.1 X.2
  map f := beside f.1 f.2
  map₂ η := besideMap η.1 η.2
  mapId X := whiskerRightIso (expandR X.1 X.2) _ ≪≫ λ_ _ ≪≫ expandL X.1 X.2
  mapComp f g := interchange (dewhiskerR f.1 g.1 _) (dewhiskerL _ f.2 g.2) (switch g.1 f.2)
  map₂_id f := by
    show whiskerRMap (𝟙 f.1) _ ▷ _ ≫ _ ◁ whiskerLMap _ (𝟙 f.2) = _
    rw [whiskerRMap_id, whiskerLMap_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  map₂_comp η θ := by
    show whiskerRMap (η.1 ≫ θ.1) _ ▷ _ ≫ _ ◁ whiskerLMap _ (η.2 ≫ θ.2) = _
    rw [whiskerRMap_comp, whiskerLMap_comp, comp_whiskerRight, whiskerLeft_comp]
    simp only [besideMap, Category.assoc]
    rw [← whisker_exchange_assoc]
  map₂_whisker_left f g h η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact interchange_naturality_left _ (dewhiskerR _ _ _) (dewhiskerR _ _ _) _
      (whiskerRMap_whiskerLeft _ _ _) _ (dewhiskerL _ _ _) (dewhiskerL _ _ _) _
      (whiskerLMap_whiskerLeft _ _ _) (switch _ _) (switch _ _) _ (switch_naturality_left _ _)
  map₂_whisker_right η h := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact interchange_naturality_right _ (dewhiskerR _ _ _) (dewhiskerR _ _ _) _
      (whiskerRMap_whiskerRight _ _ _) _ (dewhiskerL _ _ _) (dewhiskerL _ _ _) _
      (whiskerLMap_whiskerRight _ _ _) (switch _ _) (switch _ _) _ (switch_naturality_right _ _)
  map₂_associator f g h := by
    have := interchange_associator (switch g.1 f.2) (switch h.1 f.2) (switch h.1 g.2)
      (dewhiskerR _ _ _) (dewhiskerR _ _ _) (dewhiskerR _ _ _) (dewhiskerR _ _ _) _
      (dewhiskerR_assoc f.1 g.1 h.1 _) (dewhiskerL _ _ _) (dewhiskerL _ _ _) (dewhiskerL _ _ _)
      (dewhiskerL _ _ _) _ (dewhiskerL_assoc _ f.2 g.2 h.2) (dewhiskerL _ _ _) (dewhiskerR _ _ _)
      (switch _ _) (switch _ _) (switch_comp_right _ _ _) (switch_comp_left _ _ _)
    refine ((Iso.eq_comp_inv _).2 ((Iso.eq_comp_inv (whiskerLeftIso _ _)).2
      ((Category.assoc _ _ _).trans this))).trans ?_
    simp only [Category.assoc]
    rfl
  map₂_left_unitor f := interchange_leftUnitor (expandR _ _) (expandL _ _) (expandL _ _) _
    (dewhiskerR _ _ _) (dewhiskerR_leftUnitor _ _) _ (dewhiskerL _ _ _) (dewhiskerL_leftUnitor _ _)
    (switch _ _) (switch_id_right _ _)
  map₂_right_unitor f := interchange_rightUnitor (expandR _ _) (expandR _ _) (expandL _ _) _
    (dewhiskerR _ _ _) (dewhiskerR_rightUnitor _ _) _ (dewhiskerL _ _ _)
    (dewhiskerL_rightUnitor _ _) (switch _ _) (switch_id_left _ _)

end StatementNotions.HomBicategory
