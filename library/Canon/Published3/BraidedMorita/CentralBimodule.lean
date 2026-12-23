import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.RigidBrTensClosure

/-!
# The bimodule category of a central algebra

An `A`–`B`-central algebra `C` is a tensor category with a central functor `F` from `A ⊠ Bᵇᵒᵖ` to
its Drinfeld centre. Through the two restrictions of `F` the tensor categories `A` and `B` act on
the category `C`, from the left and from the right.

## Main definitions

* `Published3.CentralAlgebra.bimodule C`: the central algebra `C` as an `A`–`B`-bimodule category.
-/

namespace Published3.CentralAlgebra

open CategoryTheory MonoidalCategory PrTensor

open Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

attribute [local instance] sectLMonoidal sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction

/-- The actions `F (a ⊠ 𝟙) ⊗ c` and `c ⊗ F (𝟙 ⊠ b)` on a central algebra commute by its
associator. -/
@[instance_reducible]
noncomputable def middleAssociator (C : CentralAlg A B) :
    TensorCat.BimoduleCategory A.carrier B.carrier C.carrier where
  middleAssocIso a c b := α_ (C.left.obj a).1 c (C.right.obj b).1
  middleAssocIso_hom_naturality {a a' c c' b b'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def]
    change (((C.left.map f).f ▷ c ≫ (C.left.obj a').1 ◁ g) ▷ (C.right.obj b).1 ≫
      ((C.left.obj a').1 ⊗ c') ◁ (C.right.map h).f) ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫
        (C.left.map f).f ▷ (c ⊗ (C.right.obj b).1) ≫
          (C.left.obj a').1 ◁ (g ▷ _ ≫ _ ◁ (C.right.map h).f)
    monoidal
  pentagon_left a a' c b := by
    change (δ (C.left ⋙ Center.forget C.carrier) a a' ▷ c ≫ (α_ _ _ _).hom) ▷ (C.right.obj b).1 ≫
        (α_ _ _ _).hom ≫ (C.left.obj a).1 ◁ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ δ (C.left ⋙ Center.forget C.carrier) a a' ▷ _ ≫ (α_ _ _ _).hom
    monoidal
  pentagon_right a c b b' := by
    change (α_ _ _ _).hom ≫
        (C.left.obj a).1 ◁ (c ◁ δ (C.right ⋙ Center.forget C.carrier) b b' ≫ (α_ _ _ _).inv) =
      (((C.left.obj a).1 ⊗ c) ◁ δ (C.right ⋙ Center.forget C.carrier) b b' ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).hom ▷ (C.right.obj b').1 ≫ (α_ _ _ _).hom
    monoidal
  triangle_left c b := by
    change (α_ _ _ _).hom ≫ η (C.left ⋙ Center.forget C.carrier) ▷ _ ≫ (λ_ _).hom =
      (η (C.left ⋙ Center.forget C.carrier) ▷ c ≫ (λ_ _).hom) ▷ (C.right.obj b).1
    monoidal
  triangle_right a c := by
    change (α_ _ _ _).hom ≫
        (C.left.obj a).1 ◁ (c ◁ η (C.right ⋙ Center.forget C.carrier) ≫ (ρ_ _).hom) =
      _ ◁ η (C.right ⋙ Center.forget C.carrier) ≫ (ρ_ _).hom
    monoidal

/-- **A central algebra as a bimodule category.** The category of an `A`–`B`-central algebra `C`
with the left action `a ⊙ c = F (a ⊠ 𝟙) ⊗ c` of `A` and the right action `c ⊙ b = c ⊗ F (𝟙 ⊠ b)` of
`B`, where `F` is the central functor of `C`. The middle associator is the associator of `C`.

See more: brochier-jordan-snyder-dualizability p.34
Convention: the source has modules over one braided tensor category, which for bimodules is `A ⊠ Bᵒᵖ`. -/
noncomputable def bimodule (C : CentralAlg A B) : BimodCatB A.toTensCat B.toTensCat where
  carrier := C.carrier
  leftAction := C.leftAction
  rightAction := C.rightAction
  bimodule := middleAssociator C
  isLocallyPresentable := C.toTensCat.isPrTensor.locallyPresentable
  leftAction_bilinear := PrTensorLemmas.leftAction_isCocontinuousBilinear C
  rightAction_bilinear := C.rightAction_isCocontinuousBilinear

end Published3.CentralAlgebra
