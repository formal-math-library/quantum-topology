/-
The simplicially enriched Yoneda lemma for diagrams of simplicial sets.
-/
import Canon.Lemmas.Links3.SimplicialSet.Corepresented

/-!
# The mapping space out of a corepresented diagram

An object `j` of a category `J` corepresents a diagram of simplicial sets of the shape `J`, the sets
of morphisms out of `j` regarded as constant simplicial sets.  By the simplicially enriched Yoneda
lemma the natural maps from it to a diagram `Y` form a simplicial set isomorphic to `Y j`.

## Main definitions

* `Published3.evalCorepresented j Y`: the isomorphism, evaluation at the identity of `j`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SimplicialPresheaf

noncomputable section

namespace Published3

/-- The isomorphism of the simplicially enriched Yoneda lemma, from the mapping space of the diagram
corepresented by the object `j` of a category `J` to a diagram `Y` of simplicial sets of the shape
`J`, to the simplicial set `Y j`.  The corepresented diagram consists of the sets of morphisms from
`j` as constant simplicial sets.  The isomorphism sends a natural family of maps to its value at the
identity of `j`; its inverse sends a point `y` of `Y j` to the natural map that takes a morphism `g`
from `j` to `Y g y`.

See more: standard textbooks -/
def evalCorepresented {J : Type u} [SmallCategory J] (j : J) (Y : J ⥤ SSet.{u}) :
    mappingSpace (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y ≅ Y.obj j where
  hom := lift (SSet.const (𝟙 j)) (𝟙 _) ≫
    (homEquiv (𝟙 (mappingSpace (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y))).app j
  inv := homEquiv.symm (corepresentedAction j Y)
  hom_inv_id := lift_app_comp_homEquiv_symm
  inv_hom_id := homEquiv_symm_comp_lift_app

end Published3

end
