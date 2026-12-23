/-
Projections of levelwise homotopy fibre products, and induced maps between them.
-/
import Canon.HigherCat.UnderlyingSegal
import Canon.Published2.HomotopyFibreProduct.Levelwise

/-!
# Maps of levelwise homotopy fibre products

The levelwise homotopy fibre product `X ×ʰ_Z Y` of two maps of simplicial spaces, or of diagrams of
spaces of any shape, has a projection to each factor, and a map of cospans induces a map between
the levelwise homotopy fibre products.

## Main definitions

* `Published2.HomotopyFibreProduct.levelwise.fst`, `Published2.HomotopyFibreProduct.levelwise.snd`:
  the two projections.
* `Published2.HomotopyFibreProduct.levelwise.map`: the map induced by a map of cospans.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.HomotopyFibreProduct

variable {J : Type*} [Category J] {X Y Z X' Y' Z' : J ⥤ SSet.{u}}

/-- The *first projection* `X ×ʰ_Z Y ⟶ X` of the levelwise homotopy fibre product: at every index
it sends a triple of a point of `X`, a point of `Y` and a path to the point of `X`.

See more: standard textbooks -/
noncomputable def levelwise.fst (f : X ⟶ Z) (g : Y ⟶ Z) : levelwise f g ⟶ X :=
  hoPullbackFunctor.fst f g

/-- The *second projection* `X ×ʰ_Z Y ⟶ Y` of the levelwise homotopy fibre product: at every index
it sends a triple of a point of `X`, a point of `Y` and a path to the point of `Y`.

See more: standard textbooks -/
noncomputable def levelwise.snd (f : X ⟶ Z) (g : Y ⟶ Z) : levelwise f g ⟶ Y where
  app j := hoPullback.snd (f.app j) (g.app j)
  naturality _ _ φ := hoPullback.map_snd _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The map `X ×ʰ_Z Y ⟶ X' ×ʰ_{Z'} Y'` of levelwise homotopy fibre products that is *induced by a
map of cospans*, that is by maps `a : X ⟶ X'`, `b : Y ⟶ Y'` and `c : Z ⟶ Z'` with
`f ≫ c = a ≫ f'` and `g ≫ c = b ≫ g'`: at every index it sends a triple `(x, y, γ)` to
`(a x, b y, c ∘ γ)`.

See more: lurie-classification-tft-cobordism-hypothesis p.28
Convention: the source has the induced map for spaces; here it is taken level by level, and spaces are simplicial sets, with the path space model of the homotopy fibre product. -/
noncomputable def levelwise.map {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g') :
    levelwise f g ⟶ levelwise f' g' :=
  hoPullbackFunctor.map a b c hf hg

end Published2.HomotopyFibreProduct
