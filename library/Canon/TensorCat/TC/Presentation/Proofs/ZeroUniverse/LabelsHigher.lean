/-
Bimodule functors and bimodule transformations as cells of a model of the Morita 3-category.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Bridge.Proofs.HigherCat.Components
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.Labels
import Canon.Lemmas.HigherCat.ToComponents

/-!
# 2-morphisms and 3-morphisms of a model

In a model of the Morita 3-category a right exact bimodule functor `f` of `TensorCat` labels the
image under `HigherCat.homTo₂` of the cell of its translation, and a bimodule transformation the
image under `HigherCat.homTo₃`. These labels exhaust the 2- and 3-morphisms, reflect equivalences,
take identities to identities up to equivalence, and leave the spaces of 3-morphisms homotopy
discrete.

* `exists_isEquivalentObj_functor`, `isEquivalentObj_functor_iff`;
* `exists_isEquivalentObj_transformation`,
  `isEquivalentObj_transformation_iff`, `isHomotopyDiscrete_transformations`.
-/


noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.ZeroUniverse

open Canon Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat.FinBimodCat
open MultiSimplicialSpace (Hom identity)

variable {k : Type} [Field k] (T : TensorMoritaModel k)
  {C D : TensorCat.FinTensorCat.{0, 0, 1} k} {M N : TensorCat.FinBimodCat k C D}

/-- The space of arrows between two arrows is a complete Segal space. -/
theorem isCompleteNFoldSegal_two {x y : ((ofGammaSpace T.category.space).obj (1 : ℕ)).Obj}
    (f g : (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) x y).Obj) :
    IsCompleteNFoldSegal (TensorCat.twoHom _ f g) :=
  isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_one T) x y) f g

/-- The space of arrows between two arrows between arrows is a complete 0-fold Segal space. -/
theorem isCompleteNFoldSegal_three {x y : ((ofGammaSpace T.category.space).obj (1 : ℕ)).Obj}
    {f g : (TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) x y).Obj}
    (s t : (TensorCat.twoHom _ f g).Obj) :
    IsCompleteNFoldSegal ((TensorCat.twoHom _ f g).homSpace s t) :=
  isCompleteNFoldSegal_homSpace ((isCompleteNFoldSegal_two T) f g) s t

/-- Every arrow between labelled arrows is equivalent to that of a bimodule functor. -/
theorem exists_isEquivalentObj_functor
    (x : (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
      (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
      (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).Obj) :
    ∃ f : M ⟶ N, IsEquivalentObj (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f))) x := by
  obtain ⟨F, hF⟩ := exists_isEquivalentObj_objMap ((isCompleteNFoldSegal_two T) _ _) _
    (isWeakEquivalence_homTo₂ (isInjectivelyFibrant_one T) _ _ _)
    (T.exhaustive.2.1.2.2.1 M.toOther N.toOther) x
  exact ⟨ofOtherFunctor F, hF⟩

/-- Bimodule functors have equivalent cells exactly when they are isomorphic. -/
theorem isEquivalentObj_functor_iff (f g : M ⟶ N) :
    IsEquivalentObj (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g))) ↔ Nonempty (f ≅ g) :=
  (isEquivalentObj_objMap_iff ((isCompleteNFoldSegal_two T) _ _) _
    (isWeakEquivalence_homTo₂ (isInjectivelyFibrant_one T) _ _ _) _ _).trans
    ((T.exhaustive.2.2.2.2 (toOtherFunctor f) (toOtherFunctor g)).trans
      nonempty_iso_toOtherFunctor_iff)

/-- The identity functor labels an arrow equivalent to the identity arrow. -/
theorem isEquivalentObj_functor_id (M : TensorCat.FinBimodCat k C D) :
    IsEquivalentObj (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther)))
      (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor (𝟙 M))))
      ((TensorCat.oneHom ((ofGammaSpace T.category.space).obj (1 : ℕ)) _ _).idHom
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))) :=
  (congrArg (IsEquivalentObj _ _) (objMap_homToMap_identity _ _)).mp
    ((isEquivalentObj_objMap_iff ((isCompleteNFoldSegal_two T) _ _) _
      (isWeakEquivalence_homTo₂ (isInjectivelyFibrant_one T) _ _ _) _ _).2
      (T.functorComposition.2.1 M.toOther).symm)

/-- Every arrow between labelled 2-morphisms is equivalent to that of a bimodule
transformation. -/
theorem exists_isEquivalentObj_transformation {f g : M ⟶ N}
    (x : ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
      (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
      (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g)))).Obj) :
    ∃ η : f ⟶ g, IsEquivalentObj ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g))))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η))) x := by
  obtain ⟨θ, hθ⟩ := exists_isEquivalentObj_objMap ((isCompleteNFoldSegal_three T) _ _) _
    (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_one T) _ _ _)
    (T.exhaustive.2.1.2.2.2.1 (toOtherFunctor f) (toOtherFunctor g)).2 x
  obtain ⟨η, rfl⟩ := toOtherTransformation.surjective θ
  exact ⟨η, hθ⟩

/-- Bimodule transformations have equivalent cells exactly when they are equal. -/
theorem isEquivalentObj_transformation_iff {f g : M ⟶ N} (η θ : f ⟶ g) :
    IsEquivalentObj ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g))))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η)))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation θ))) ↔ η = θ :=
  (isEquivalentObj_objMap_iff ((isCompleteNFoldSegal_three T) _ _) _
    (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_one T) _ _ _) _ _).trans
    ((T.exhaustive.2.1.2.2.2.1 (toOtherFunctor f) (toOtherFunctor g)).1.eq_iff.trans
      toOtherTransformation.injective.eq_iff)

/-- The identity transformation labels an arrow equivalent to the identity arrow. -/
theorem isEquivalentObj_transformation_id (f : M ⟶ N) :
    IsEquivalentObj ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f))))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation (𝟙 f))))
      ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).idHom
          (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))) :=
  (congrArg (IsEquivalentObj _ _) (objMap_homToMap_identity _ _)).mp
    ((isEquivalentObj_objMap_iff ((isCompleteNFoldSegal_three T) _ _) _
      (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_one T) _ _ _) _ _).2
      ((T.functorComposition.1 (toOtherFunctor f)).1.symm))

/-- The spaces of arrows between labelled 2-morphisms are homotopy discrete. -/
theorem isHomotopyDiscrete_transformations (f g : M ⟶ N) :
    TensorCat.IsHomotopyDiscrete ((TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
      (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
      (objMap (homTo _ _ _) (T.cells.bimodule N.toOther))).homSpace
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f)))
        (objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor g)))).core := by
  refine (isWeakEquivalence_toComponents_iff_exists _).1
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
      (isWeakEquivalence_homTo₃ (isInjectivelyFibrant_one T)
        (T.cells.functor (toOtherFunctor f)) (T.cells.functor (toOtherFunctor g))
        (op (zeroIndex 0)))).1
      (@isWeakEquivalence_toComponents_of_components _ ?_ fun c => ?_))
  · exact kanComplex_of_isInjectivelyFibrant (MultiSimplicialSpace.isInjectivelyFibrant_hom _ _
      (MultiSimplicialSpace.isInjectivelyFibrant_hom _ _
        (MultiSimplicialSpace.isInjectivelyFibrant_hom _ _ (isInjectivelyFibrant_one T)))) _
  obtain ⟨θ, hθ⟩ := (T.exhaustive.2.1.2.2.2.1 (toOtherFunctor f) (toOtherFunctor g)).2 c
  exact (congrArg (fun c => Canon.IsWeakEquivalence
    (Limits.terminal.from (componentsSubcomplex _ {c} : SSet))) hθ).mp
      (T.exhaustive.2.1.2.2.2.2 θ)

end FusionFieldTheory.ZeroUniverse

end
