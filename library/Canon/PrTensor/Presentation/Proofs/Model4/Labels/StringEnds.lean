import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifyEnds
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Chains
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Segal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.SpectatorFibrant
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringEndsPair

/-!
# Sources and targets of the classified strings of grids

Over one point and along the lengths of strings, the lines of a replacement of the spaces of
strings of grids are those of the diagram with the second index of grids fixed. So equivalences of
edges are fibred over pairs of equivalences of their ends, and the classification along the
lengths of strings has Kan fibrations as sources and targets.

## Main results

* `GridDiagram.hasFibrantEnds_classify_strings`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel

open Canon Universe MultiSimplicialSpace MultiSimplex

/-- Along the lengths of strings, the indices over a point of the direction of chains and a fixed
index of grids are those of the diagram with that index fixed. -/
def fixedSecondLineIso (q l a : SimplexCategory) :
    directionFunctor 2 ((cons 3).obj (a, ![q, l, ⦋0⦌])) ≅
      directionFunctor 1 ((cons 2).obj (a, ![⦋0⦌, ⦋0⦌])) ⋙ insertSecond q :=
  NatIso.ofComponents (fun _ ↦ Pi.isoMk fun j ↦ eqToIso (by fin_cases j <;> rfl))
    fun {_ _} _ ↦ funext fun j ↦ by fin_cases j <;> rfl

/-- The lines are natural in the first index. -/
theorem fixedSecondLineIso_natural (q l : SimplexCategory) {a a' : SimplexCategory} (θ : a ⟶ a')
    (b : SimplexCategory) :
    ((directionFunctors (2 : Fin 4)).map ((cons 3).map (X := (a, ![q, l, ⦋0⦌]))
        (Y := (a', ![q, l, ⦋0⦌])) (Prod.mkHom θ (𝟙 _)))).app b ≫
          (fixedSecondLineIso q l a').hom.app b =
      (fixedSecondLineIso q l a).hom.app b ≫ (insertSecond q).map
        (((directionFunctors (1 : Fin 3)).map ((cons 2).map (X := (a, ![⦋0⦌, ⦋0⦌]))
          (Y := (a', ![⦋0⦌, ⦋0⦌])) (Prod.mkHom θ (𝟙 _)))).app b) :=
  funext fun j ↦ by fin_cases j <;> rfl

namespace GridDiagram

variable (X : GammaSpace.{w} 4) (q l : SimplexCategory)

/-- The lines along the lengths of strings with the second index of grids fixed. -/
def fixedSecondLine (a : SimplexCategory) :
    ((restrictIndices (insertSecond q) X).level 1).direction 1
        ((cons 2).obj (a, ![⦋0⦌, ⦋0⦌])) ≅
      (X.level 1).direction 2 ((cons 3).obj (a, ![q, l, ⦋0⦌])) :=
  NatIso.ofComponents
    (fun b ↦ (X.level 1).mapIso ((fixedSecondLineIso q l a).app b.unop).op)
    fun {_ _} f ↦ by
      change (X.level 1).map _ ≫ (X.level 1).map _ = (X.level 1).map _ ≫ (X.level 1).map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (X.level 1).map
        (Quiver.Hom.unop_inj ((fixedSecondLineIso q l a).hom.naturality f.unop).symm)

/-- The vertices along the lengths of strings with the second index of grids fixed. -/
noncomputable def fixedSecondVertices (a : SimplexCategory) :
    (directionVertices 1 ((restrictIndices (insertSecond q) X).level 1)).obj
        (headIndex a (op ![⦋0⦌, ⦋0⦌])) ≅
      (directionVertices 2 (X.level 1)).obj (headIndex a (op ![q, l, ⦋0⦌])) :=
  Functor.isoWhiskerRight (fixedSecondLine X q l a)
    ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌))

/-- Fixing the second index commutes with restriction to the ends of the first direction. -/
theorem fixedSecondVertices_succEnd (e : Fin 2) :
    (fixedSecondVertices X q l ⦋1⦌).hom ≫
        succEnd (1 : Fin 3) (X.level 1) e (op ![q, l, ⦋0⦌]) =
      succEnd (0 : Fin 2) ((restrictIndices (insertSecond q) X).level 1) e (op ![⦋0⦌, ⦋0⦌]) ≫
        (fixedSecondVertices X q l ⦋0⦌).hom := by
  refine NatTrans.ext (funext fun b ↦ ?_)
  refine congrArg (fun f ↦ NatTrans.app f (op ⦋0⦌))
    (show (X.level 1).map _ ≫ (X.level 1).map _ = (X.level 1).map _ ≫ (X.level 1).map _ from ?_)
  exact ((X.level 1).map_comp _ _).symm.trans ((congrArg (X.level 1).map (Quiver.Hom.unop_inj
    (fixedSecondLineIso_natural q l (SimplexCategory.δ e) b.unop))).trans
      ((X.level 1).map_comp _ _))

variable {G : GridDiagram.{w}} (hG : G.IsSegalGrid) {X} {η : G.stringSpace ⟶ X}
  (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η)

include hG hX hη

/-- Over one point equivalences of edges of the first direction along the lengths of strings are
fibred over pairs of equivalences of their ends. -/
theorem fibration_lift_coreMap_strings :
    Fibration (lift
      (SSet.coreMap (succEnd (1 : Fin 3) (X.level 1) 1 (op ![q, l, ⦋0⦌])))
      (SSet.coreMap (succEnd (1 : Fin 3) (X.level 1) 0 (op ![q, l, ⦋0⦌])))) := by
  have hX' := isInjectivelyFibrant_restrictIndices_insertSecond hX q
  have hη' := isLevelwiseWeakEquivalence_restrictUnit hη q
  have hf := fibration_lift_coreMap_succEnd (i := (0 : Fin 2))
    (X := (restrictIndices (insertSecond q) X).level 1) (hX'.gammaLevel _)
    ((hG.isStringDiagram_atSecond q).isSegalAlong_level hX' hη' 1) ![⦋0⦌, ⦋0⦌]
    (Universe.TensorMoritaDiagram.hasLiftingProperty_invertibleArrowsOver_endsPair
      (hG.isSegalDiagram_atSecond q) (hG.isStringDiagram_atSecond q) hX' hη')
  let Φ := fixedSecondVertices X q l
  have := isIso_coreMap (Φ ⦋1⦌).hom
  have := isIso_coreMap (Φ ⦋0⦌).hom
  have c := fun e ↦ congrArg SSet.coreMap (fixedSecondVertices_succEnd X q l e)
  simp only [SSet.coreMap_comp] at c
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf ⊢
  refine (MorphismProperty.cancel_left_of_respectsIso _ (SSet.coreMap (Φ ⦋1⦌).hom) _).1 ?_
  rw [CartesianMonoidalCategory.comp_lift, c 1, c 0, ← CartesianMonoidalCategory.lift_map]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hf

/-- Over one point the classification along the lengths of strings has Kan fibrations as sources
and targets. -/
theorem hasFibrantEnds_classify_strings :
    HasFibrantEnds (MultiSimplicialSpace.classify 2 (X.level 1)) :=
  hasFibrantEnds_classify_succ (1 : Fin 3) (hX.gammaLevel _)
    (isSegalAlong_level hG.isStringDiagram_atSecond hX hη 1) fun k ↦ by
      have e : zeroAbove (1 : Fin 3) k = ![k 0, k 1, ⦋0⦌] :=
        funext fun j ↦ by fin_cases j <;> rfl
      rw [e]
      exact fibration_lift_coreMap_strings (k 0) (k 1) hG hX hη

end GridDiagram

end BraidedDualizability.BrTensModel
