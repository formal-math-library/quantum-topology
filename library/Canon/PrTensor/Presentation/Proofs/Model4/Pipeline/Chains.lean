import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.ColumnSegal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.LevelOneComplete
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Space

/-!
# Strings and chains of grids

In an injectively fibrant diagram receiving a levelwise weak equivalence from the spaces of
strings of grids the lengths of strings form Segal spaces and the lengths of chains complete
Segal spaces.  The classification along the lengths of strings has Kan values and is a Segal
space in both of these directions.

## Main results

* `GridDiagram.isSegalAlong_level`
* `GridDiagram.isCompleteSegalSpace_chainDirection_level`
* `GridDiagram.isSegalSpace_stringDirection_classify`
* `GridDiagram.isSegalSpace_chainDirection_classify`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Universe MultiSimplicialSpace

namespace GridDiagram

variable (G : GridDiagram.{w})

/-- The direction of the lengths of strings of grids is the space of chains of a column. -/
def stringDirectionIso (m : ℕ) (k : MultiSimplex 4) :
    columnSpace ((G.atSecond (k 1)).column (Canon.SegalGamma.mk m) (op (k 0))) (op (k 3)) ≅
      (G.stringSpace.level m).direction 2 k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun {_ _} _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The direction of the lengths of chains is the classifying diagram of a category of strings of
grids. -/
def chainDirectionIso (m : ℕ) (k : MultiSimplex 4) :
    classifyingSpace (G.obj (Canon.SegalGamma.mk m, op (k 0), op (k 1), op (k 2))) ≅
      (G.stringSpace.level m).direction 3 k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} f ↦
    ((Category.comp_id _).trans
      (congrArg
        (coreNerve.{w}.map (X := (G.obj (Canon.SegalGamma.mk m, op (k 0), op (k 1), op (k 2)), a))
          (Y := (G.obj (Canon.SegalGamma.mk m, op (k 0), op (k 1), op (k 2)), b)))
        (show ((𝟙 _, f) : _ × _) =
            (G.map (𝟙 (Canon.SegalGamma.mk m, op (k 0), op (k 1), op (k 2))), f) from
          Prod.ext (G.map_id _).symm rfl))).trans (Category.id_comp _).symm

/-- The spaces of strings of grids are Segal spaces in the lengths of strings. -/
theorem isSegalSpace_stringDirection (h : ∀ q, (G.atSecond q).IsStringDiagram) (m : ℕ)
    (k : MultiSimplex 4) : ((G.stringSpace.level m).direction 2 k).IsSegalSpace :=
  (((h (k 1)).isStringColumn _ _).isSegalSpace_columnSpace _).of_levelwise
    (TensorMoritaDiagram.isLevelwiseWeakEquivalence_of_iso (G.stringDirectionIso m k))
    fun _ ↦ G.kanComplex_stringSpace _

/-- The spaces of strings of grids are complete Segal spaces in the lengths of chains. -/
theorem isCompleteSegalSpace_chainDirection (m : ℕ) (k : MultiSimplex 4) :
    ((G.stringSpace.level m).direction 3 k).IsCompleteSegalSpace :=
  (isCompleteSegalSpace_classifyingSpace _).of_levelwise
    (TensorMoritaDiagram.isLevelwiseWeakEquivalence_of_iso (G.chainDirectionIso m k))
    fun _ ↦ G.kanComplex_stringSpace _

variable {G} {X : GammaSpace.{w} 4} {η : G.stringSpace ⟶ X}

/-- A fibrant replacement of the spaces of strings of grids consists of spaces of Segal lines
along the lengths of strings. -/
theorem isSegalAlong_level (h : ∀ q, (G.atSecond q).IsStringDiagram)
    (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η) (m : ℕ) :
    IsSegalAlong 2 (X.level m) where
  isDiscretelyFibrant k := isDiscretelyFibrant_direction (hX.gammaLevel _) 2 k
  isSegalSpace k := (G.isSegalSpace_stringDirection h m k).of_levelwise
    (F := Functor.whiskerLeft (directionFunctor 2 k).op
      ((Functor.curry.map η).app (Canon.SegalGamma.mk m)))
    (fun _ ↦ hη _) fun _ ↦ hX.kanComplex_obj _

/-- A fibrant replacement of the spaces of strings of grids is complete in the lengths of
chains. -/
theorem isCompleteSegalSpace_chainDirection_level (hX : IsInjectivelyFibrant X)
    (hη : IsLevelwiseWeakEquivalence η) (m : ℕ) (k : MultiSimplex 4) :
    ((X.level m).direction 3 k).IsCompleteSegalSpace :=
  (G.isCompleteSegalSpace_chainDirection m k).of_levelwise
    (F := Functor.whiskerLeft (directionFunctor 3 k).op
      ((Functor.curry.map η).app (Canon.SegalGamma.mk m)))
    (fun _ ↦ hη _) fun _ ↦ hX.kanComplex_obj _

/-- The classification along the lengths of strings has Kan values. -/
theorem kanComplex_classify (h : ∀ q, (G.atSecond q).IsStringDiagram)
    (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η)
    (p : Canon.SegalGamma × (MultiSimplex 4)ᵒᵖ) :
    SSet.KanComplex ((GammaSpace.classify 2 X).obj p) :=
  GammaSpace.kanComplex_classify_obj 2 (isSegalAlong_level h hX hη) p

/-- The levels of the classification along the lengths of strings have Kan values. -/
theorem kanComplex_level_classify (h : ∀ q, (G.atSecond q).IsStringDiagram)
    (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η) (m : ℕ)
    (j : (MultiSimplex 4)ᵒᵖ) : SSet.KanComplex (((GammaSpace.classify 2 X).level m).obj j) :=
  kanComplex_classify h hX hη (Canon.SegalGamma.mk m, j)

/-- A level of the classification along the lengths of strings in a direction receives a weak
equivalence from the classification of the level. -/
theorem isLevelwiseWeakEquivalence_levelClassify (X : GammaSpace.{w} 4) (m : ℕ) :
    IsLevelwiseWeakEquivalence (GammaSpace.levelClassifyMap 2 X m) :=
  fun _ ↦ IsWeakEquivalence.id _

/-- The classification along the lengths of strings is a Segal space in that direction. -/
theorem isSegalSpace_stringDirection_classify (h : ∀ q, (G.atSecond q).IsStringDiagram)
    (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η) (m : ℕ)
    (k : MultiSimplex 4) :
    (((GammaSpace.classify 2 X).level m).direction 2 k).IsSegalSpace :=
  (isSegalSpace_direction_classify_self (isSegalAlong_level h hX hη m) k).of_levelwise
    (isLevelwiseWeakEquivalence_direction (isLevelwiseWeakEquivalence_levelClassify X m) 2 k)
    fun b ↦ kanComplex_level_classify h hX hη m (op ((directionFunctor 2 k).obj b.unop))

/-- The classification along the lengths of strings is a Segal space in the lengths of chains. -/
theorem isSegalSpace_chainDirection_classify (h : ∀ q, (G.atSecond q).IsStringDiagram)
    (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η) (m : ℕ)
    (k : MultiSimplex 4) :
    (((GammaSpace.classify 2 X).level m).direction 3 k).IsSegalSpace :=
  (GammaSpace.isSegalSpace_classify_of_gt (γ := Canon.SegalGamma.mk m) hX
    (isSegalAlong_level h hX hη m) k (by decide)
    fun k' ↦ (isCompleteSegalSpace_chainDirection_level hX hη m k').toIsSegalSpace).of_levelwise
    (isLevelwiseWeakEquivalence_direction (isLevelwiseWeakEquivalence_levelClassify X m) 3 k)
    fun b ↦ kanComplex_level_classify h hX hη m (op ((directionFunctor 3 k).obj b.unop))

end GridDiagram

end BraidedDualizability.BrTensModel
