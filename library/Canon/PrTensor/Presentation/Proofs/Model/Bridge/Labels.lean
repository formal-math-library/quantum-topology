import Canon.Bridge.Proofs.HigherCat.Components
import Canon.Lemmas.HigherCat.ToComponents
import Canon.PrTensor.Presentation.Proofs.TensPort.LevelFibrant
import Canon.PrTensor.Presentation.Proofs.TensPort.LabelTools
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model.TensCells

/-!
# The cells of a model as labels

An exhaustive assignment of cells in an injectively fibrant diagram with complete value at one
point gives labels of objects, 1-, 2- and 3-morphisms of that value: they reach all cells up to
equivalence and are faithful in the top dimension, whose spaces are homotopy discrete; identity
cells give identity labels and triangles of transformations composite arrows.

## Main definitions

* `BraidedDualizability.TensModel.TensCells.one`, `two`, `three`: the labels.

## Main results

* `BraidedDualizability.TensModel.TensCells.exists_isEquivalentObj_functor` and its companions:
  the labels are exhaustive.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom identity)
open PrTensor (TensCat BimodCatB)

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

namespace TensCells

variable {k : Type u} [Field k] {X : Canon.GammaSpace.{u + 1} 3} (A : TensCells k X)

variable {C D : TensCat k} {M N : BimodCatB C D}

/-- The label of a bimodule category. -/
abbrev one (M : BimodCatB C D) :
    (((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).Obj :=
  objMap (homTo _ _ _) (A.bimodule M)

/-- The label of a bimodule functor. -/
abbrev two (f : M ⟶ N) :
    ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
      (A.one N)).Obj :=
  objMap (homTo₂ _ _ _) (A.functor f)

/-- The label of a bimodule transformation. -/
abbrev three {f g : M ⟶ N} (η : f ⟶ g) :
    (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
      (A.one N)).homSpace (A.two f) (A.two g)).Obj :=
  objMap (homTo₃ _ _ _) (A.transformation η)

variable (hX : Canon.IsInjectivelyFibrant X)
  (hc : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ)))

include hX in
/-- The value at one point is injectively fibrant. -/
theorem isInjectivelyFibrant_value : Canon.IsInjectivelyFibrant ((ofGammaSpace X).obj (1 : ℕ)) :=
  BrTensModel.Universe.GammaSpace.isInjectivelyFibrant_level hX 1

variable {A}

include hc in
/-- Every object is equivalent to that of a tensor category. -/
theorem exists_isEquivalentObj_obj (hE : A.IsExhaustive) (x : ((ofGammaSpace X).obj (1 : ℕ)).Obj) :
    ∃ C : TensCat k, IsEquivalentObj ((ofGammaSpace X).obj (1 : ℕ)) (A.obj C) x := by
  obtain ⟨C, hC⟩ := hE.obj_surjective (SSet.π₀.mk x)
  exact ⟨C, (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 hC⟩

include hX hc in
/-- Every 1-morphism between labelled objects is equivalent to that of a bimodule category. -/
theorem exists_isEquivalentObj_bimodule (hE : A.IsExhaustive)
    (x : (((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).Obj) :
    ∃ M : BimodCatB C D,
      IsEquivalentObj (((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)) (A.one M) x :=
  exists_isEquivalentObj_objMap (isCompleteNFoldSegal_homSpace hc _ _) _
    (isWeakEquivalence_homTo (isInjectivelyFibrant_value hX) _ _ _) (hE.bimodule_surjective C D) x

include hX hc in
/-- Every 2-morphism between labelled 1-morphisms is equivalent to that of a bimodule functor. -/
theorem exists_isEquivalentObj_functor (hE : A.IsExhaustive)
    (x : ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
      (A.one N)).Obj) :
    ∃ f : M ⟶ N, IsEquivalentObj
      ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M) (A.one N))
        (A.two f) x :=
  exists_isEquivalentObj_objMap
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc _ _) _ _) _
    (isWeakEquivalence_homTo₂ (isInjectivelyFibrant_value hX) _ _ _) (hE.functor_surjective M N) x

include hX hc in
/-- Every 3-morphism between labelled 2-morphisms lies in the component of a transformation. -/
theorem exists_isEquivalentObj_transformation (hE : A.IsExhaustive) {f g : M ⟶ N}
    (x : (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
      (A.one N)).homSpace (A.two f) (A.two g)).Obj) :
    ∃ η : f ⟶ g, IsEquivalentObj _ (A.three η) x :=
  exists_isEquivalentObj_objMap
    (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc _ _) _ _) _ _) _
    (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_value hX) _ _ _)
    (hE.transformation_bijective f g).2 x

include hX hc in
/-- Transformations with equivalent labels are equal. -/
theorem eq_of_isEquivalentObj_three (hE : A.IsExhaustive) {f g : M ⟶ N} (η θ : f ⟶ g)
    (h : IsEquivalentObj
      (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
        (A.one N)).homSpace (A.two f) (A.two g)) (A.three η) (A.three θ)) : η = θ :=
  (hE.transformation_bijective f g).1
    ((isEquivalentObj_objMap_iff
      (isCompleteNFoldSegal_homSpace
        (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc _ _) _ _) _ _) _
      (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_value hX) _ _ _) _ _).1 h)

include hX in
/-- The spaces of 3-morphisms between labelled 2-morphisms are homotopy discrete. -/
theorem isHomotopyDiscrete_transformations (hE : A.IsExhaustive) (f g : M ⟶ N) :
    TensorCat.IsHomotopyDiscrete
      (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
        (A.one N)).homSpace (A.two f) (A.two g)).core := by
  refine (isWeakEquivalence_toComponents_iff_exists _).1
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
      (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_value hX) (A.functor f) (A.functor g)
        (op (zeroIndex 0)))).1
      (@isWeakEquivalence_toComponents_of_components _ ?_ fun c => ?_))
  · exact kanComplex_of_isInjectivelyFibrant
      (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _
        (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _
          (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _
            (isInjectivelyFibrant_value hX)))) _
  obtain ⟨θ, rfl⟩ := (hE.transformation_bijective f g).2 c
  exact hE.isWeakEquivalence_component θ

include hX hc in
/-- An identity bimodule category in the component of the identity cell gives an identity
label. -/
theorem isEquivalentObj_idHom (M : BimodCatB C C)
    (h : SSet.π₀.mk (identity (A.obj C)) = SSet.π₀.mk (A.bimodule M)) :
    IsEquivalentObj (((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj C)) (A.one M)
      (((ofGammaSpace X).obj (1 : ℕ)).idHom (A.obj C)) :=
  (congrArg (IsEquivalentObj _ _) (objMap_homTo_identity (X := (ofGammaSpace X).obj (1 : ℕ))
    (A.obj C))).mp ((isEquivalentObj_objMap_iff (isCompleteNFoldSegal_homSpace hc _ _) _
      (isWeakEquivalence_homTo (isInjectivelyFibrant_value hX) _ _ _) _ _).2 h.symm)

include hX hc in
/-- An identity functor in the component of the identity cell gives an identity label. -/
theorem isEquivalentObj_idHom₂ (M : BimodCatB C D)
    (h : SSet.π₀.mk (identity (A.bimodule M)) = SSet.π₀.mk (A.functor (𝟙 M))) :
    IsEquivalentObj
      ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M) (A.one M))
      (A.two (𝟙 M))
      ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).idHom (A.one M)) :=
  (congrArg (IsEquivalentObj _ _) (objMap_homToMap_identity _ _)).mp
    ((isEquivalentObj_objMap_iff
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc _ _) _ _) _
      (isWeakEquivalence_homTo₂ (isInjectivelyFibrant_value hX) _ _ _) _ _).2 h.symm)

include hX hc in
/-- The identity transformation has an identity label. -/
theorem isEquivalentObj_idHom₃ (hF : A.FunctorComposites) (f : M ⟶ N) :
    IsEquivalentObj
      (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
        (A.one N)).homSpace (A.two f) (A.two f))
      (A.three (𝟙 f))
      (((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M)
        (A.one N)).idHom (A.two f)) :=
  (congrArg (IsEquivalentObj _ _) (objMap_homToMap_identity _ _)).mp
    ((isEquivalentObj_objMap_iff
      (isCompleteNFoldSegal_homSpace
        (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc _ _) _ _) _ _) _
      (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_value hX) _ _ _) _ _).2
      (congrArg SSet.π₀.mk (hF.identity_functor f)).symm)

include hc in
/-- The label of a composite of transformations is a composite of their labels. -/
theorem isCompositeArrow_three (hF : A.FunctorComposites) {f g h : M ⟶ N} (η : f ⟶ g)
    (θ : g ⟶ h) :
    TensorCat.IsCompositeArrow
      ((((ofGammaSpace X).obj (1 : ℕ)).homSpace (A.obj C) (A.obj D)).homSpace (A.one M) (A.one N))
      (A.three η) (A.three θ) (A.three (η ≫ θ)) := by
  obtain ⟨σ, hσ⟩ := hF.exists_comp_transformation η θ
  exact isCompositeArrow_of_isComposite _
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hc _ _) _ _) hσ

end TensCells

end BraidedDualizability.TensModel

end
