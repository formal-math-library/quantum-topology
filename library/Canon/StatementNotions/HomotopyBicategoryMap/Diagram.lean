/-
The homotopy 2-categories of a diagram of Segal spaces.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.MapComposition

/-!
# The homotopy 2-categories of a diagram of Segal spaces

Maps of n-fold Segal spaces, `n ≥ 2`, act on their homotopy 2-categories functorially. So a diagram
of such spaces has a diagram of bicategories.

## Main definitions

* `StatementNotions.homotopyBicategories T hT`: the homotopy 2-categories of a diagram `T`.
-/

universe u v w

open CategoryTheory HigherCat CobordismLurie

namespace StatementNotions

/-- The homotopy 2-categories of the values of a diagram `T` of n-fold Segal spaces, `n ≥ 2`, with
the pseudofunctors of its maps.

See more: standard textbooks -/
noncomputable def homotopyBicategories {n : ℕ} {J : Type w} [Category.{v} J]
    (T : J ⥤ NUpleSimplicialSpace.{u} (n + 2)) (hT : ∀ j, IsNFoldSegal (T.obj j)) :
    J ⥤ Bicat.{u, u, u} where
  obj j := .of (HomotopyBicategory (T.obj j) (hT j))
  map f := homotopyBicategoryMap (T.map f)
  map_id j := (congrArg _ (T.map_id j)).trans homotopyBicategoryMap_id
  map_comp f g := (congrArg _ (T.map_comp f g)).trans (homotopyBicategoryMap_comp _ _)

end StatementNotions
