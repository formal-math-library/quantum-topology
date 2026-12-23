/-
The maps that belong to the homotopy fibre product of simplicial sets.
-/
import Canon.Lemmas.FurtherTheory.RelativeMapping.NerveFibreProduct

/-!
# The maps of the homotopy fibre product

The homotopy fibre product `HigherCat.hoPullback f g` of two maps `f : X ⟶ Z` and `g : Y ⟶ Z` of
simplicial sets consists of triples of a simplex `x` of `X`, a simplex `y` of `Y` and a path from
`f x` to `g y`.  This file names the maps that come with it.

## Main definitions

* `Published3.pathEnds`: the map of the path space that takes the two ends of a path.
* `Published3.HomotopyFibreProduct.fst`: the projection to the source of the first map.
* `Published3.HomotopyFibreProduct.path`: the map to the path space of the base.
* `Published3.HomotopyFibreProduct.homotopy`: the homotopy between the two maps to the base.
* `Published3.HomotopyFibreProduct.ofNerve`: the map from the nerve of the categorical fibre
  product to the homotopy fibre product of the nerves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits HigherCat

namespace Published3

/-- The end point map of the path space `Z^{Δ[1]}` of a simplicial set `Z`: it sends a path to the
pair of its start and its end.

See more: lurie-htt p.161 -/
noncomputable def pathEnds (Z : SSet.{u}) : pathSpace Z ⟶ Z ⊗ Z :=
  lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)

namespace HomotopyFibreProduct

variable {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The projection of the homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` to `X`, which
sends a triple `(x, y, γ)` to `x`.

See more: lurie-classification-tft-cobordism-hypothesis p.28
Convention: spaces are simplicial sets and a path is a map from the standard 1-simplex, as for `HigherCat.hoPullback`. -/
noncomputable def fst : hoPullback f g ⟶ X :=
  hoPullback.fst f g

/-- The map from the homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` to the path space of
`Z`, which sends a triple `(x, y, γ)` to the path `γ` from `f x` to `g y`.

See more: lurie-classification-tft-cobordism-hypothesis p.28
Convention: spaces are simplicial sets and a path is a map from the standard 1-simplex, as for `HigherCat.hoPullback`. -/
noncomputable def path : hoPullback f g ⟶ pathSpace Z :=
  hoPullback.path f g

/-- The homotopy between the two maps from the homotopy fibre product of `f : X ⟶ Z` and
`g : Y ⟶ Z` to `Z`: at the time `t` the triple `(x, y, γ)` is at the point `γ t` of its path, which
leads from `f x` to `g y`.

See more: lurie-classification-tft-cobordism-hypothesis p.28
Convention: spaces are simplicial sets and a path is a map from the standard 1-simplex, as for `HigherCat.hoPullback`. -/
noncomputable def homotopy : SSet.Homotopy (fst f g ≫ f) (hoPullback.snd f g ≫ g) where
  h := (β_ _ _).hom ≫ MonoidalClosed.uncurry (path f g)
  h₀ := (pathSpace.comp_ev (path f g) 0).symm.trans (hoPullback.condition₀ f g).symm
  h₁ := (pathSpace.comp_ev (path f g) 1).symm.trans (hoPullback.condition₁ f g).symm
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The comparison of fibre products for functors `F : C ⥤ E` and `G : D ⥤ E`: the map from the
nerve of the categorical fibre product, whose objects are an object `c` of `C`, an object `d` of
`D` and an isomorphism from `F c` to `G d`, to the homotopy fibre product of the nerves of `F` and
`G`.  The isomorphisms become the paths.

See more: standard textbooks -/
noncomputable def ofNerve {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    (F : C ⥤ E) (G : D ⥤ E) :
    nerve (CategoricalPullback F G) ⟶ hoPullback (nerveMap F) (nerveMap G) :=
  FurtherTheory.RelativeMapping.nerveToHoPullback F G

end HomotopyFibreProduct

end Published3
