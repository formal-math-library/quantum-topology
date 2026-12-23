/-
The pseudofunctor of homotopy 2-categories of a map of Segal spaces.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.StatementNotions.HomotopyBicategory.SimplexSpaceMap
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The homotopy 2-category as a functor

A map of n-fold Segal spaces, `n ≥ 2`, induces a pseudofunctor of their homotopy 2-categories.

## Main definitions

* `StatementNotions.homotopyBicategoryMap φ`: the pseudofunctor of a map `φ`.
-/

universe u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

namespace StatementNotions

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  {hY : IsNFoldSegal Y}

/-- The functor `h₂` on a map `φ : X ⟶ Y` of n-fold Segal spaces, `n ≥ 2`: a pseudofunctor from the
homotopy 2-category of `X` to that of `Y`. On objects it is `φ`, and from the category of
1-morphisms between two objects to that between their images it is the functor of homotopy
categories of the map that `φ` induces on the spaces of arrows. The image of a 2-simplex over two
1-morphisms compares the composite of their images with the image of their composite, and
identities go to identities. -/
noncomputable def homotopyBicategoryMap (φ : X ⟶ Y) :
    HomotopyBicategory X hX ⥤ᵖ HomotopyBicategory Y hY :=
  let θ := simplexDiagramMap φ hX hY
  let hP := isSegalDiagram_simplexDiagram hX
  let hQ := isSegalDiagram_simplexDiagram hY
  { obj a := ⟨objMap φ a.obj⟩
    map {a b} f := (θ.edge a.obj b.obj).obj f
    map₂ {a b} _ _ η := (θ.edge a.obj b.obj).map η
    map₂_id {a b} f := (θ.edge a.obj b.obj).map_id f
    map₂_comp {a b} _ _ _ η ζ := (θ.edge a.obj b.obj).map_comp η ζ
    mapId a := eqToIso (θ.obj_unitObj (simplexDiagramMap_basePoint φ hX hY) a.obj)
    mapComp f g := (θ.compIso hP hQ f g).symm
    map₂_whisker_left f _ _ η := θ.map_compFunctor_left hP hQ f η
    map₂_whisker_right η f := θ.map_compFunctor_right hP hQ η f
    map₂_associator f g h := θ.map_assocIso hP hQ f g h
    map₂_left_unitor f := θ.map_leftIso hP hQ (simplexDiagramMap_basePoint φ hX hY) f
    map₂_right_unitor f := θ.map_rightIso hP hQ (simplexDiagramMap_basePoint φ hX hY) f }

end StatementNotions
