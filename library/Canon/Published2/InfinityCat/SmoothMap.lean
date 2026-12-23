import Canon.Export.Higher.RightAnodyne
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Smooth maps of simplicial sets

A map `X ⟶ Y` of simplicial sets is smooth when base change along it preserves right anodyne maps.

## Main definitions

* `Published2.smoothSimplicialMaps`: the class of smooth maps.
-/

namespace Published2

universe u

open CategoryTheory

/-- The class of *smooth* maps of simplicial sets: the maps `p : X ⟶ Y` such that for every right
anodyne map `A ⟶ B` over `Y` the map `A ×_Y X ⟶ B ×_Y X` is right anodyne.

See more: lurie-htt p.249 ; lurie-htt p.250 -/
def smoothSimplicialMaps : MorphismProperty SSet.{u} := fun _ Y p =>
  ∀ ⦃A B : Over Y⦄ (i : A ⟶ B), Export.rightAnodyne i.left →
    Export.rightAnodyne ((Over.pullback p).map i).left

end Published2
