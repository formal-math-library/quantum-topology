import Canon.Bridge.Proofs.HigherCat.Cells.NaturalComposite
import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.LabelsHigher
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.ModelComposites

/-!
# Composition of 3-morphisms of a model

A strict triangle of a space, pushed forward along a map into a complete space, shows that the
image of its long face is a composite arrow of the images of the other two. For the comparison of
the 3-morphisms of a model this says that the labels of bimodule transformations compose.

* `isCompositeArrow_of_isComposite`: the general fact;
* `isCompositeArrow_transformation`: transformations.
-/


noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.ZeroUniverse

open HigherCat HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The image of a strict triangle along a map into a complete space exhibits the image of its
long face as a composite of the images of the two others. -/
theorem isCompositeArrow_of_isComposite (φ : X ⟶ Y) (hY : IsCompleteNFoldSegal Y) {x y z : X.Obj}
    {f : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h : (Canon.MultiSimplicialSpace.Hom x z).Object}
    {σ : Canon.MultiSimplicialSpace.Simplices X 2}
    (hσ : Canon.MultiSimplicialSpace.IsComposite f g h σ) :
    TensorCat.IsCompositeArrow Y (objMap (homToMap φ x y) f) (objMap (homToMap φ y z) g)
      (objMap (homToMap φ x z) h) := by
  refine ⟨objMap (compSpaceMap φ x y z) (objMap (triTo x y z) (triObj σ hσ)), ?_, ?_, ?_⟩
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 (congrArg SSet.π₀.mk ?_)
    exact (congrArg (fun ψ => objMap ψ (objMap (triTo x y z) (triObj σ hσ)))
        (compSpaceMap_comp_compFirst φ x y z)).trans
      (congrArg (objMap (homSpaceMap φ x y))
        ((congrArg (fun ψ => objMap ψ (triObj σ hσ)) (triTo_comp_compFirst x y z)).trans
          (congrArg (objMap (homTo X x y)) (objMap_triFace₂_triObj σ hσ))))
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 (congrArg SSet.π₀.mk ?_)
    exact (congrArg (fun ψ => objMap ψ (objMap (triTo x y z) (triObj σ hσ)))
        (compSpaceMap_comp_compSecond φ x y z)).trans
      (congrArg (objMap (homSpaceMap φ y z))
        ((congrArg (fun ψ => objMap ψ (triObj σ hσ)) (triTo_comp_compSecond x y z)).trans
          (congrArg (objMap (homTo X y z)) (objMap_triFace₀_triObj σ hσ))))
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 (congrArg SSet.π₀.mk ?_)
    exact (congrArg (fun ψ => objMap ψ (objMap (triTo x y z) (triObj σ hσ)))
        (compSpaceMap_comp_compComposite φ x y z)).trans
      (congrArg (objMap (homSpaceMap φ x z))
        ((congrArg (fun ψ => objMap ψ (triObj σ hσ)) (triTo_comp_compComposite x y z)).trans
          (congrArg (objMap (homTo X x z)) (objMap_triFace₁_triObj σ hσ))))

end FusionFieldTheory.ZeroUniverse

namespace FusionFieldTheory.ZeroUniverse

open Canon Canon.TensorMoritaModel

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

variable {k : Type} [Field k] (T : TensorMoritaModel k)

/-- The label of a composite of bimodule transformations is a composite of their labels. -/
theorem isCompositeArrow_transformation {C D : TensorCat.FinTensorCat.{0, 0, 1} k}
    {M N : TensorCat.FinBimodCat k C D} {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h) :
    TensorCat.IsCompositeArrow (TensorCat.twoHom ((ofGammaSpace T.category.space).obj (1 : ℕ))
        (objMap (homTo _ _ _) (T.cells.bimodule M.toOther))
        (objMap (homTo _ _ _) (T.cells.bimodule N.toOther)))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η)))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation θ)))
      (objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation (η ≫ θ)))) := by
  obtain ⟨σ, hσ⟩ := exists_transformationSimplex T η θ
  exact isCompositeArrow_of_isComposite _
    (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_one T) _ _) _ _) hσ

end FusionFieldTheory.ZeroUniverse

end
