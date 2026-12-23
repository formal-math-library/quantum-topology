/-
The tricategory of a 3-fold Segal space.
-/
import Canon.StatementNotions.HomotopyBicategoryMap.Diagram

/-!
# The tricategory of a 3-fold Segal space

A 3-fold Segal space `V` has a tricategory: its objects, its 1-morphisms and 2-morphisms, and its
3-morphisms up to homotopy. The composite of two 1-morphisms is determined by `V` only up to
equivalence. So the tricategory is described without a choice of composites, by the bicategories of
all strings of composable 1-morphisms together with their composites.

## Main definitions

* `StatementNotions.homotopyTricategory hV`: the tricategory of a 3-fold Segal space.
-/

universe u

noncomputable section

open CategoryTheory HigherCat CobordismLurie

namespace StatementNotions

/-- The spaces of simplices with given vertices in the first direction of `V`, with restriction
along maps of labelled simplices. -/
def simplexSpaces {n : ℕ} (V : NUpleSimplicialSpace.{u} (n + 1)) :
    (LabelledSimplex V.Obj)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} n where
  obj s := simplexSpace V s.unop.vert
  map f := simplexMap V f.unop
  map_id s := simplexMap_id V s.unop
  map_comp f g := simplexMap_comp V g.unop f.unop

/-- The *tricategory of a 3-fold Segal space* `V`, in Segal form. To a simplex `s` whose vertices
are labelled with objects of `V` belongs the homotopy 2-category of the simplices of `V` with these
vertices. On an edge these are the 1-morphisms between two objects, with the 2-morphisms between
them and the 3-morphisms up to homotopy. On a triangle they are the composable pairs of 1-morphisms
with a composite. Maps of labelled simplices restrict to composites and insert identities.

A choice of composites gives an equivalent tricategory in algebraic form, with a composition, an
associator, unitors and all their coherence
(`StatementNotions.SegalTricategory.exists_isTriequivalence`).

See more: bdh-conformal-nets-v p.10
Convention: the tricategory is in Segal form, so composition is given by the simplices of `V` and no composites are chosen; a Γ-object has the tricategory of its value at `⟨1⟩`. -/
def homotopyTricategory {V : NUpleSimplicialSpace.{u} 3} (hV : IsNFoldSegal V) :
    (LabelledSimplex V.Obj)ᵒᵖ ⥤ Bicat.{u, u, u} :=
  homotopyBicategories (simplexSpaces V) fun s => isNFoldSegal_simplexSpace hV s.unop.vert

end StatementNotions
