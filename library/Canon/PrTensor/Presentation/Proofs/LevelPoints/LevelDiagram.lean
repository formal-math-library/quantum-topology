import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelMoves

/-!
# The diagrams of level diagrams in the bicategory of families of presentable categories

Over a simplicial set with a map to the nerve of the category of places, a level diagram gives the
diagram of the families of categories of its restrictions.  A morphism of level diagrams gives a
transformation of these diagrams, and an icon gives a modification.

## Main definitions

* `BraidedDualizability.TensModel.levelDiagram`: the diagram of a level diagram.
* `BraidedDualizability.TensModel.levelTrans`: the transformation of a morphism, as a functor.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory PrTensor Published2.DuskinNerve

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation (Diagrams mapDiagram mapDiagram_mapDiagram valueTrans valuesAt)
open ComparisonTheorems.TCPresentation.Points (Place)

variable (k : Type w) [Field k] (m a : ℕ)

/-- The normal pseudofunctor of two variables that sends a level diagram and a place to the family
of categories of the restriction of the level diagram to the place. -/
def levelFamilies : StrictlyUnitaryPseudofunctor
    (LevelData k m (Fin (a + 1)) × LocallyDiscrete (Place.{u} m a)) (PrOp2.{w} k) :=
  (levelCharts k m a).comp (PrOp2.Chart.realize k)

variable {k m a} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))

/-- The diagram of the families of categories of a level diagram at places. -/
def levelDiagram (L : LevelData k m (Fin (a + 1))) : Diagrams K (PrOp2.{w} k) :=
  valuesAt (levelFamilies k m a) P L

/-- The diagram of the points of a level diagram at places. -/
def levelPoints (L : LevelData k m (Fin (a + 1))) : Diagrams K (PrOp2.Chart.{w} k) :=
  valuesAt (levelCharts k m a) P L

/-- The families of categories of a level diagram are those of the charts of its points. -/
theorem levelDiagram_as (L : LevelData k m (Fin (a + 1))) :
    (levelDiagram P L).as = mapDiagram (PrOp2.Chart.realize k) (levelPoints P L).as :=
  (mapDiagram_mapDiagram (levelCharts k m a) (PrOp2.Chart.realize k) _).symm

/-- The transformation of diagrams of a morphism of level diagrams, as a functor. -/
def levelTrans (L M : LevelData k m (Fin (a + 1))) :
    LevelHom L M ⥤ (levelDiagram P L ⟶ levelDiagram P M) :=
  valueTrans (levelFamilies k m a) P L M

end BraidedDualizability.TensModel
