/-
The cells of a model of the Morita 3-category label a presentation.
-/
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.LabelsCompose
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.LabelsComposite
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.LabelsHorizontal
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.LabelsProductNatural

/-!
# The presentation labelled by a model of the Morita 3-category

* `FusionFieldTheory.presentationOfModel`: the cells of a model, read by `HigherCat.homTo`,
  `HigherCat.homTo₂` and `HigherCat.homTo₃`, label those of its 3-fold space, so a model with
  symmetric products gives a `TensorCat.TCPresentation` if its space is the 3-category of finite
  tensor categories.

The files of this directory redo, for fields in `Type` and directly over the model of
`Canon.Other.Proofs`, the construction of `Canon.Bridge.Proofs.TensorCat.TC.ModelPresentation`: that
one is over copies in all universes under the names of the originals, and cannot be imported
together with the files about bordism categories.
-/


noncomputable section

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

namespace FusionFieldTheory.ZeroUniverse

open Canon

/-- The presentation labelled by the cells of a model whose products are the symmetric family of
Deligne products, if the space of the model is the 3-category of finite tensor categories. -/
def _root_.FusionFieldTheory.presentationOfModel {k : Type} [Field k] [PerfectField k]
    (T : TensorMoritaModel k)
    (hsym : TensorCat.TCPresentation.IsDeligneSymmetric (ofGammaSpace T.category.space)
      (fun C => T.cells.obj C.toOther)
      (fun {_ _} M => objMap (homTo _ _ _) (T.cells.bimodule M.toOther)))
    (hT : ComparisonTheorems.TCPresentation.IsTC k (ofGammaSpace T.category.space)) :
    TensorCat.TCPresentation k (ofGammaSpace T.category.space) where
  monoidal := isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal
  obj C := T.cells.obj C.toOther
  one M := objMap (homTo _ _ _) (T.cells.bimodule M.toOther)
  two f := objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f))
  three η := objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η))
  cells := ⟨fun x => exists_isEquivalentObj_obj T x, fun x => exists_isEquivalentObj_bimodule T x,
    fun x => exists_isEquivalentObj_functor T x,
    fun x => exists_isEquivalentObj_transformation T x,
    fun {C D} => isEquivalentObj_obj_iff T C D, fun {_ _ M N} => isEquivalentObj_bimodule_iff T M N,
    fun {_ _ _ _ f g} => isEquivalentObj_functor_iff T f g,
    fun η θ h => (isEquivalentObj_transformation_iff T η θ).1 h,
    fun f g => isHomotopyDiscrete_transformations T f g⟩
  one_regular C := (isEquivalentObj_regular T) C
  two_id M := (isEquivalentObj_functor_id T) M
  three_id f := (isEquivalentObj_transformation_id T) f
  composition B C D := (isNaturalComposite_composition T) B C D
  three_hcomp M N Q := (isNaturalComposite_horizontal T) M N Q
  three_comp η θ := (isCompositeArrow_transformation T) η θ
  product :=
    ⟨(isSymmetricMonoidalComplete_ofGammaSpace T.category.symmetricMonoidal).1, (isUnitObj_vect T),
      hsym, fun TC TD => (isSymmetricTensorFamily_product_two T) TC TD,
      fun E E' => (isSymmetricTensorFamily_product_three T) E E'⟩
  isTC := hT

end FusionFieldTheory.ZeroUniverse
