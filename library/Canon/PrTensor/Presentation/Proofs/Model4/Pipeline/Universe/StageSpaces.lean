import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TwoStages
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Pipeline
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringEndsPair

/-!
# The stages of the space of a diagram of strings

The replaced strings are Segal spaces along the second direction and, over one point, their
classification there has Kan fibrations as sources and targets. Each stage maps by a weak
equivalence to the next replacement.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace GammaSpace

open Canon.GammaSpace

variable {n : ℕ} (i : Fin n) (A : GammaSpace.{w} n) (m : ℕ)

/-- A classification of a level as a level of the classification. -/
noncomputable def levelClassifyMap :
    MultiSimplicialSpace.classify i (A.level m) ⟶ (classify i A).level m where
  app _ := 𝟙 _
  naturality k k' f := by
    let G := A.levels ⋙ MultiSimplicialSpace.classifyFunctor i
    change (G.obj (SegalGamma.mk m)).map f ≫ 𝟙 _ =
      𝟙 _ ≫ (G.map (𝟙 _)).app k ≫ (G.obj (SegalGamma.mk m)).map f
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp,
      Category.comp_id]

/-- A map out of a classification, on a level. -/
noncomputable def levelComparison {Z : GammaSpace.{w} n} (η : classify i A ⟶ Z) :
    MultiSimplicialSpace.classify i (A.level m) ⟶ Z.level m :=
  levelClassifyMap i A m ≫ (Functor.curry.map η).app (SegalGamma.mk m)

/-- A weak equivalence out of a classification is one on levels. -/
theorem isLevelwiseWeakEquivalence_levelComparison {Z : GammaSpace.{w} n} {η : classify i A ⟶ Z}
    (hη : IsLevelwiseWeakEquivalence η) :
    IsLevelwiseWeakEquivalence (levelComparison i A m η) := fun k ↦
  (IsWeakEquivalence.id _).comp (hη (SegalGamma.mk m, k))

/-- The classification has Kan values when every level is a Segal space along the direction. -/
theorem kanComplex_classify_obj {A : GammaSpace.{w} n}
    (hA : ∀ m, MultiSimplicialSpace.IsSegalAlong i (A.level m))
    (p : SegalGamma × (MultiSimplex n)ᵒᵖ) : SSet.KanComplex ((classify i A).obj p) :=
  MultiSimplicialSpace.kanComplex_classify (hA p.1.card) p.2

end GammaSpace

namespace TensorMoritaDiagram

open MultiSimplicialSpace

variable {P : TensorMoritaDiagram.{w}}

/-- A fibrant replacement of the space of strings is a space of Segal lines along the second
direction. -/
theorem IsStringDiagram.isSegalAlong_level (h : P.IsStringDiagram) {X : GammaSpace.{w} 3}
    {η : P.stringSpace ⟶ X} (hX : IsInjectivelyFibrant X) (hη : IsLevelwiseWeakEquivalence η)
    (m : ℕ) : IsSegalAlong 1 (X.level m) where
  isDiscretelyFibrant k := isDiscretelyFibrant_direction (hX.gammaLevel _) 1 k
  isSegalSpace k := (h.isSegalSpace_direction m k).of_levelwise
    (F := Functor.whiskerLeft (directionFunctor 1 k).op
      ((Functor.curry.map η).app (SegalGamma.mk m)))
    (fun _ ↦ hη _) fun _ ↦ hX.kanComplex_obj _

variable (P) in
/-- The replaced strings are injectively fibrant. -/
theorem isInjectivelyFibrant_replacedStrings : IsInjectivelyFibrant P.replacedStrings :=
  InjectiveReplacement.isInjectivelyFibrant P.kanComplex_stringSpace

/-- The replaced strings are spaces of Segal lines along the second direction. -/
theorem IsStringDiagram.isSegalAlong_replacedStrings (h : P.IsStringDiagram) (m : ℕ) :
    IsSegalAlong 1 (P.replacedStrings.level m) :=
  h.isSegalAlong_level P.isInjectivelyFibrant_replacedStrings
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace) m

/-- Over one point the column stage has Kan fibrations as sources and targets. -/
theorem IsSegalDiagram.hasFibrantEnds_classify_replacedStrings (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) :
    HasFibrantEnds (MultiSimplicialSpace.classify 1 (P.replacedStrings.level 1)) := by
  refine hasFibrantEnds_classify_second (P.isInjectivelyFibrant_replacedStrings.gammaLevel _)
    (h.isSegalAlong_replacedStrings 1) ?_
  have e : (![⦋0⦌, ⦋0⦌] : MultiSimplex 2) = MultiSimplex.zero 2 :=
    funext fun i ↦ by fin_cases i <;> rfl
  exact e ▸ hasLiftingProperty_invertibleArrowsOver_endsPair hs h
    P.isInjectivelyFibrant_replacedStrings
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace)

/-- The replaced columns are injectively fibrant. -/
theorem IsStringDiagram.isInjectivelyFibrant_replacedColumns (h : P.IsStringDiagram) :
    IsInjectivelyFibrant P.replacedColumns :=
  InjectiveReplacement.isInjectivelyFibrant
    (GammaSpace.kanComplex_classify_obj 1 h.isSegalAlong_replacedStrings)

variable (P) in
/-- The classified replaced strings over one point in the replaced columns. -/
noncomputable def toReplacedColumns :
    MultiSimplicialSpace.classify 1 (P.replacedStrings.level 1) ⟶ P.replacedColumns.level 1 :=
  GammaSpace.levelComparison 1 P.replacedStrings 1 (InjectiveReplacement.unit P.columnStage)

variable (P) in
/-- The classified replaced columns over one point in the space of the diagram. -/
noncomputable def toMoritaSpace :
    MultiSimplicialSpace.classify 0 (P.replacedColumns.level 1) ⟶ P.moritaSpace.level 1 :=
  GammaSpace.levelComparison 0 P.replacedColumns 1 (InjectiveReplacement.unit P.edgeStage)

variable (P) in
/-- The classified replaced strings are weakly equivalent to the replaced columns. -/
theorem isLevelwiseWeakEquivalence_toReplacedColumns :
    IsLevelwiseWeakEquivalence P.toReplacedColumns :=
  GammaSpace.isLevelwiseWeakEquivalence_levelComparison 1 _ 1
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.columnStage)

variable (P) in
/-- The classified replaced columns are weakly equivalent to the space of the diagram. -/
theorem isLevelwiseWeakEquivalence_toMoritaSpace :
    IsLevelwiseWeakEquivalence P.toMoritaSpace :=
  GammaSpace.isLevelwiseWeakEquivalence_levelComparison 0 _ 1
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.edgeStage)

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
