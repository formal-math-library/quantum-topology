import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.ValuePoints
import Canon.PrTensor.Presentation.Proofs.LevelPoints.StringPoints

/-!
# The diagrams of the values of strings

The diagram of the values of the point of a chain of icons of normal strings is the one of the
families of categories of this chain at the places of chains.

## Main results

* `BraidedDualizability.TensModel.cellDiagram_stringPoint`: the diagram of the values.
* `BraidedDualizability.TensModel.cellDiagram_vertexPoint`: the one of a vertex of the space of
  normal strings.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat PrTensor
open HigherCat (dropFunctor initFunctor rowsAmbient takeFunctor)
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.Bridge (gammaIdentity)

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation BrTensModel.Universe
open ComparisonTheorems.TCPresentation.Points (Place chainPlaces placeFunctor)

/-- The places of the values of families of algebras are the places of chains. -/
theorem overFunctor_comp_allPlaces {a : SimplexCategory} {I : Fin 1 → SimplexCategory}
    (h : (fun _ => a) = I) : (NDelta.overFunctor.{u} 1).map (eqToHom h) ≫
      lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ allPlaces (FinPtd.ofGamma.obj (1 : ℕ)) I ≍
        chainPlaces.{u} a.len := by
  subst h
  refine heq_of_eq ?_
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

variable {k : Type w} [Field k] {K : Fin (1 + 1 + 1) → SimplexCategory}
  {V : Fin ((K 1).len + 1) → LevelData k 1 (Fin ((K 0).len + 1))}
  (X : Fin ((K 2).len + 1) ⥤ LevelString V) (hX : ∀ i, (LevelString.core V).IsNormal (X.obj i))

/-- The diagram of the values of a chain of icons of normal strings. -/
theorem cellDiagram_stringPoint : cellDiagram (stringPoint X hX) =
    valuesOver (levelFamilies k 1 (K 0).len) ((LevelString.core V).simplex X hX)
      (chainPlaces (K 0).len) := by
  have h : (fun _ => K 0) = (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K) :=
    funext fun i => congrArg K (by fin_cases i; rfl)
  have e := eq_of_heq (overFunctor_comp_allPlaces.{w + 2} h)
  rw [← firstIndex_hom K h] at e
  exact (cellDiagram_valuePoint (levelFamilies k 1 (K 0).len) _ _).trans
    (congrArg (valuesOver (levelFamilies k 1 (K 0).len) _) e)

/-- The diagram of the values of a vertex of the space of normal strings, for any chain of icons of
strings with given vertices. -/
theorem cellDiagram_vertexPoint {K : Fin 3 → SimplexCategory}
    {z : ((normalStrings k).stringSpace.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌}
    {V : Fin ((K 1).len + 1) → (moritaCondition k).Obj 1 (Fin ((K 0).len + 1))}
    {X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V}
    (h : X ⋙ LevelCondition.stringIncl V = stringChain z)
    (hX : ∀ i, (LevelString.core _).IsNormal (X.obj i)) :
    cellDiagram (vertexPoint z) =
      valuesOver (levelFamilies k 1 (K 0).len) ((LevelString.core _).simplex X hX)
        (chainPlaces (K 0).len) :=
  (congrArg cellDiagram (vertexPoint_eq h hX)).trans (cellDiagram_stringPoint X hX)

end BraidedDualizability.TensModel
