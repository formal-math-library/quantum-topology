import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PairFibration
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictLifts

/-!
# Pairs of ends along a later direction and maps of spaces

A map of multi-simplicial spaces maps lines and pairs of ends along a later direction, by weak
equivalences when it is one levelwise. Where source and target are Kan fibrations, so is each
level of the pair of ends along a later direction.

* `BraidedDualizability.BrTensModel.endsBaseMap`
* `BraidedDualizability.BrTensModel.fibration_endsMap_app`
* `BraidedDualizability.BrTensModel.hasLiftingProperty_invertibleArrowsOver_endsMap`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace Canon.MultiSimplex

variable {n : ℕ} (j : Fin n) (k : MultiSimplex n) {W W' : MultiSimplicialSpace.{u} (n + 1)}

/-- A map on lines in a later direction. -/
abbrev laterLineApp (T : W ⟶ W') (b : SimplexCategory) :
    laterLine j k W b ⟶ laterLine j k W' b :=
  Functor.whiskerLeft _ T

/-- A map commutes with restriction of lines to an end. -/
theorem laterLineApp_comm (T : W ⟶ W') {b b' : SimplexCategory} (θ : b ⟶ b') :
    laterLineApp j k T b' ≫ laterLineMap j k W' θ = laterLineMap j k W θ ≫ laterLineApp j k T b :=
  NatTrans.ext (funext fun _ ↦ (T.naturality _).symm)

/-- A map on pairs of lines over the objects. -/
noncomputable abbrev endsBaseMap (T : W ⟶ W') : endsBase j k W ⟶ endsBase j k W' :=
  pullback.map _ _ _ _ (laterLineApp j k T ⦋0⦌) (laterLineApp j k T ⦋0⦌) (𝟙 _)
    (SimplicialSpace.isTerminalPoint.hom_ext _ _) (SimplicialSpace.isTerminalPoint.hom_ext _ _)

/-- A map commutes with the pairs of ends. -/
theorem laterLineApp_endsMap (T : W ⟶ W') :
    laterLineApp j k T ⦋1⦌ ≫ endsMap j k W' = endsMap j k W ≫ endsBaseMap j k T := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, endsBaseMap, pullback.map, pullback.lift_fst]
    refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((laterLineApp_comm j k T _).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).symm
  · rw [Category.assoc, Category.assoc, endsBaseMap, pullback.map, pullback.lift_snd]
    refine (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((laterLineApp_comm j k T _).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).symm

variable (W) in
/-- A level of the pairs of lines is a product. -/
theorem isIso_lift_endsBase (a : SimplexCategoryᵒᵖ) :
    IsIso (lift ((pullback.fst _ _ : endsBase j k W ⟶ _).app a)
      ((pullback.snd _ _ : endsBase j k W ⟶ _).app a)) :=
  isIso_lift_of_isPullback ((IsPullback.of_hasPullback
    (SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine j k W ⦋0⦌))).map
      ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj a))
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The pairs of lines of a space with Kan values have Kan values. -/
theorem kanComplex_endsBase (hW : ∀ p, SSet.KanComplex (W.obj p)) (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((endsBase j k W).obj a) := by
  have := isIso_lift_endsBase j k W a
  have : ∀ b, SSet.KanComplex ((laterLine j k W b).obj a) := fun _ ↦ hW _
  have : SSet.KanComplex ((laterLine j k W ⦋0⦌).obj a ⊗ (laterLine j k W ⦋0⦌).obj a) :=
    kanComplex_tensor
  exact kanComplex_of_iso (asIso (lift ((pullback.fst _ _ : endsBase j k W ⟶ _).app a)
    ((pullback.snd _ _ : endsBase j k W ⟶ _).app a))).symm

/-- A levelwise weak equivalence gives one of pairs of lines. -/
theorem isWeakEquivalence_endsBaseMap {T : W ⟶ W'} (hT : IsLevelwiseWeakEquivalence T)
    (a : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((endsBaseMap j k T).app a) := by
  have := isIso_lift_endsBase j k W a
  have := isIso_lift_endsBase j k W' a
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
    (lift ((pullback.fst _ _ : endsBase j k W' ⟶ _).app a)
      ((pullback.snd _ _ : endsBase j k W' ⟶ _).app a)))).1 ?_
  have e : (endsBaseMap j k T).app a ≫ lift ((pullback.fst _ _ : endsBase j k W' ⟶ _).app a)
      ((pullback.snd _ _ : endsBase j k W' ⟶ _).app a) =
    lift ((pullback.fst _ _ : endsBase j k W ⟶ _).app a)
      ((pullback.snd _ _ : endsBase j k W ⟶ _).app a) ≫
        ((laterLineApp j k T ⦋0⦌).app a ⊗ₘ (laterLineApp j k T ⦋0⦌).app a) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_map]
    congr 1
    · exact NatTrans.congr_app (pullback.lift_fst _ _ _) a
    · exact NatTrans.congr_app (pullback.lift_snd _ _ _) a
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp ((hT _).tensorHom (hT _))

/-- Where source and target are Kan fibrations, each level of the pair of ends is one. -/
theorem fibration_endsMap_app (hW : HasFibrantEnds W) (a : SimplexCategoryᵒᵖ) :
    Fibration ((endsMap j k W).app a) := by
  have := isIso_lift_endsBase j k W a
  let ψ := fun b : SimplexCategory ↦ W.map ((consDirectionIso j k b).inv.app a.unop).op
  have hψ : ∀ b, IsIso (ψ b) := fun b ↦
    (W.mapIso ((consDirectionIso j k b).app a.unop).symm.op).isIso_hom
  have hf := hW (op ((directionFunctor j k).obj a.unop))
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf ⊢
  refine (MorphismProperty.cancel_right_of_respectsIso _ _
    (lift ((pullback.fst _ _ : endsBase j k W ⟶ _).app a)
      ((pullback.snd _ _ : endsBase j k W ⟶ _).app a))).1 ?_
  rw [CartesianMonoidalCategory.comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app]
  have h₁ : endsMap j k W ≫ pullback.fst _ _ = laterLineMap j k W (SimplexCategory.δ 1) :=
    pullback.lift_fst _ _ _
  have h₀ : endsMap j k W ≫ pullback.snd _ _ = laterLineMap j k W (SimplexCategory.δ 0) :=
    pullback.lift_snd _ _ _
  rw [h₁, h₀]
  refine (MorphismProperty.cancel_left_of_respectsIso _ (ψ ⦋1⦌) _).1 ?_
  have := hψ ⦋0⦌
  have : IsIso (ψ ⦋0⦌ ⊗ₘ ψ ⦋0⦌) := (asIso (ψ ⦋0⦌) ⊗ᵢ asIso (ψ ⦋0⦌)).isIso_hom
  have e : ψ ⦋1⦌ ≫ lift ((laterLineMap j k W (SimplexCategory.δ 1)).app a)
        ((laterLineMap j k W (SimplexCategory.δ 0)).app a) =
      lift (W.sourceMap.app (op ((directionFunctor j k).obj a.unop)))
        (W.targetMap.app (op ((directionFunctor j k).obj a.unop))) ≫ (ψ ⦋0⦌ ⊗ₘ ψ ⦋0⦌) :=
    (CartesianMonoidalCategory.comp_lift _ _ _).trans ((congrArg₂ lift
      (laterLineMap_app_consDirectionIso _ a) (laterLineMap_app_consDirectionIso _ a)).trans
        (CartesianMonoidalCategory.lift_map _ _ _ _).symm)
  refine (congrArg (fun f ↦ SSet.modelCategoryQuillen.J.rlp f) e).mpr ?_
  exact (@MorphismProperty.cancel_right_of_respectsIso _ _ _ _ _ _ _ _ (ψ ⦋0⦌ ⊗ₘ ψ ⦋0⦌) this).2 hf

variable (W) in
/-- The two components of the pair of ends are the restrictions to the ends. -/
theorem endsMap_components :
    endsMap j k W ≫ pullback.fst _ _ = laterLineMap j k W (SimplexCategory.δ 1) ∧
      endsMap j k W ≫ pullback.snd _ _ = laterLineMap j k W (SimplexCategory.δ 0) :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- A simplex of pairs of lines is known by its two components. -/
theorem endsBase_ext {a l : SimplexCategoryᵒᵖ} {e e' : ((endsBase j k W).obj a).obj l}
    (h₁ : ((pullback.fst _ _ : endsBase j k W ⟶ _).app a).app l e =
      ((pullback.fst _ _ : endsBase j k W ⟶ _).app a).app l e')
    (h₀ : ((pullback.snd _ _ : endsBase j k W ⟶ _).app a).app l e =
      ((pullback.snd _ _ : endsBase j k W ⟶ _).app a).app l e') : e = e' := by
  have := isIso_lift_endsBase j k W a
  exact ((isIso_iff_bijective _).1 (inferInstance : IsIso
    ((lift ((pullback.fst _ _ : endsBase j k W ⟶ _).app a)
      ((pullback.snd _ _ : endsBase j k W ⟶ _).app a)).app l))).1 (Prod.ext h₁ h₀)

/-- The vertices of the lines in a later direction. -/
abbrev laterLineVertices (W : MultiSimplicialSpace.{u} (n + 1)) (a b : SimplexCategory) : Type u :=
  ((laterLine j k W a).obj (op b)) _⦋0⦌

/-- The start of an edge of a line in a later direction. -/
abbrev laterLineStart (W : MultiSimplicialSpace.{u} (n + 1)) {a : SimplexCategory}
    (f : laterLineVertices j k W a ⦋1⦌) : laterLineVertices j k W a ⦋0⦌ :=
  ((laterLine j k W a).δ 1).app (op ⦋0⦌) f

/-- The restriction of a line in a later direction to an end in the first. -/
abbrev laterLineEnd (W : MultiSimplicialSpace.{u} (n + 1)) (i : Fin 2) {b : SimplexCategory}
    (f : laterLineVertices j k W ⦋1⦌ b) : laterLineVertices j k W ⦋0⦌ b :=
  ((laterLineMap j k W (SimplexCategory.δ i)).app (op b)).app (op ⦋0⦌) f

/-- Invertible edges between pairs of vertices lift in an injectively fibrant space when they
lift exactly in a weakly equivalent one whose source and target are Kan fibrations. -/
theorem hasLiftingProperty_invertibleArrowsOver_endsMap {T : W ⟶ W'}
    (hT : IsLevelwiseWeakEquivalence T) (hK : ∀ p, SSet.KanComplex (W.obj p))
    (hW : HasFibrantEnds W) (hW' : IsInjectivelyFibrant W') (hS : IsSegalAlong j.succ W')
    (hlift : ∀ (v : laterLineVertices j k W ⦋1⦌ ⦋0⦌) (w : Fin 2 → laterLineVertices j k W ⦋0⦌ ⦋1⦌),
      (∀ i, laterLineStart j k W (w i) = laterLineEnd j k W i v) →
      ∃ f : laterLineVertices j k W ⦋1⦌ ⦋1⦌, laterLineStart j k W f = v ∧
        (∀ i, laterLineEnd j k W i f = w i) ∧ SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' (X := (laterLine j k W' ⦋1⦌).levelVertices) ((T.app _).app _ f))) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (SSet.invertibleArrowsOver (SimplicialSpace.levelVerticesMap (endsMap j k W'))) := by
  have := kanComplex_endsBase j k hW'.kanComplex_obj (op ⦋1⦌)
  have := kanComplex_endsBase j k hW'.kanComplex_obj (op ⦋0⦌)
  have := kanComplex_endsBase j k hK (op ⦋1⦌)
  have := kanComplex_endsBase j k hK (op ⦋0⦌)
  have : SSet.KanComplex ((laterLine j k W ⦋1⦌).obj (op ⦋0⦌)) := hK _
  refine hasLiftingProperty_invertibleArrowsOver_of_comparison
    (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (isInjectiveFibration_endsMap j k hW'))
    (isDiscretelyFibrant_direction hW' _ _) (isDiscretelyFibrant_endsBase hW') (hS.isSegalSpace _)
    (fibration_endsMap_app j k (fun k' ↦ fibration_source_target hW' k'.unop) _)
    (fibration_endsMap_app j k hW _)
    (laterLineApp j k T ⦋1⦌) (endsBaseMap j k T) (laterLineApp_endsMap j k T) (hT _)
    (isWeakEquivalence_endsBaseMap j k hT _) (isWeakEquivalence_endsBaseMap j k hT _)
    fun v e hve ↦ ?_
  let pr : Fin 2 → (endsBase j k W ⟶ laterLine j k W ⦋0⦌) := ![pullback.snd _ _, pullback.fst _ _]
  have hpr : ∀ i : Fin 2, endsMap j k W ≫ pr i = laterLineMap j k W (SimplexCategory.δ i) := by
    intro i
    fin_cases i
    exacts [(endsMap_components j k W).2, (endsMap_components j k W).1]
  obtain ⟨f, hf, hfw, he⟩ := hlift v (fun i ↦ ((pr i).app _).app _ e) fun i ↦
    ((ConcreteCategory.congr_hom (NatTrans.congr_app
      ((pr i).naturality (SimplexCategory.δ (1 : Fin 2)).op) _) e).symm.trans
        (congrArg (fun t ↦ ((pr i).app (op ⦋0⦌)).app (op ⦋0⦌) t) hve)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hpr i) _) _) v)
  have hF : ∀ i : Fin 2, ((pr i).app _).app _ (((endsMap j k W).app (op ⦋1⦌)).app (op ⦋0⦌) f) =
      ((pr i).app _).app _ e := fun i ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hpr i) _) _) _).trans
      (hfw i)
  exact ⟨f, hf, endsBase_ext _ _ (hF 1) (hF 0), he⟩

end BraidedDualizability.BrTensModel
