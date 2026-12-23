/-
The pseudofunctor of homotopy 2-categories of a trifunctor.
-/
import Canon.Lemmas.StatementNotions.Trifunctor.HomotopyPseudofunctor

/-!
# The pseudofunctor of homotopy 2-categories of a trifunctor

A trifunctor from a 3-fold Segal space to the tricategory of a dicategory object is defined on
classes of 2-morphisms. So it has a pseudofunctor between the homotopy 2-categories.

## Main definitions

* `StatementNotions.Trifunctor.homotopyPseudofunctor E`: this pseudofunctor.
-/

universe w u v

noncomputable section

open CategoryTheory Bicategory CobordismLurie HigherCat FieldTheoryResults

namespace StatementNotions.Trifunctor

variable {V : NUpleSimplicialSpace.{w} 3} {hV : IsNFoldSegal V} {K : ConcreteTwoCategory.{u, v}}
  {C : Dicategory K} (E : Trifunctor (homotopyTricategory hV) C.tricategory)

/-- The pseudofunctor of homotopy 2-categories of a trifunctor `E` from a 3-fold Segal space `V` to
the tricategory of a dicategory object. It has the values of `E` on objects and 1-morphisms, and
sends the class of a 2-morphism to the class of its value. The comparisons of composites and
identities are the classes of `χ` and `ι`. The laws of a pseudofunctor follow from the modifications
`ω`, `γ` and `δ` of `E`: they are proved in `Trifunctor.laws`.

See more: standard textbooks -/
def homotopyPseudofunctor : Bicat.of (HomotopyBicategory V hV) ⥤ᵖ HomotopyTwoCategory C where
  obj a := ⟨E.obj a.obj⟩
  map {a b} f := (E.arrows a.obj b.obj).obj f
  map₂ {a b} _ _ η := (E.arrows a.obj b.obj).map η
  mapId a := (E.identityIso a.obj).symm
  mapComp f g := (composeIso (isSegalDiagram_simplexDiagram hV) E.arrows E.composite f g).symm
  map₂_id f := (laws E).map₂_id f
  map₂_comp η ζ := (laws E).map₂_comp η ζ
  map₂_whisker_left f _ _ η := (laws E).map₂_whisker_left f η
  map₂_whisker_right η f := (laws E).map₂_whisker_right η f
  map₂_associator f g h := (laws E).map₂_associator f g h
  map₂_left_unitor f := (laws E).map₂_left_unitor f
  map₂_right_unitor f := (laws E).map₂_right_unitor f

end StatementNotions.Trifunctor
