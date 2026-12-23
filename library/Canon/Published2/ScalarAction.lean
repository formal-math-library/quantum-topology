/-
Finitely generated modules over an algebra as a module category over the modules over the
commutative ground ring.
-/
import Canon.Lemmas.Links2.ScalarAction.Tensor
import Canon.TensorCat.Picard.InducedBimodule

/-!
# Modules over an algebra as a bimodule category

Let `A` be an algebra over a commutative ring `S`. The tensor product over `S` of an `S`-module
and an `A`-module is an `A`-module, and so the finitely generated `S`-modules, with their tensor
product, act on the category of finitely generated `A`-modules. If `A` is also an algebra over a
commutative ring `T`, the action of the `S`-modules from the left commutes with the action of the
`T`-modules from the right.

* `Published2.ScalarAction.leftAction`: the action from the left.
* `Published2.ScalarAction.bimoduleCategory`: the bimodule category.
-/

namespace Published2.ScalarAction

open CategoryTheory MonoidalCategory TensorProduct

universe w

attribute [local instance] scalars isScalarTower_scalars

section Action

variable (S : Type w) [CommRing S] (A : Type w) [Ring A] [Algebra S A]

variable {S A} in
/-- The tensor product over `S` of an `A`-module and an `S`-module, an `A`-module. -/
private def tensor (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} S) : FGModuleCat.{w} A :=
  haveI := finite_tensor (S := S) (A := A) M V
  FGModuleCat.of A (M ⊗[S] V)

variable {S A} in
private noncomputable def tensorMap {M N : FGModuleCat.{w} A} {V W : FGModuleCat.{w} S}
    (f : M ⟶ N) (g : V ⟶ W) : tensor M V ⟶ tensor N W :=
  ObjectProperty.homMk (ModuleCat.ofHom (AlgebraTensorModule.map f.hom.hom g.hom.hom))

variable {S A} in
private noncomputable def tensorEquiv (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} S) :
    M ⊗[S] V ≃ₗ[A] tensor M V :=
  LinearEquiv.refl A (M ⊗[S] V)

/-- The action of the finitely generated modules over a commutative ring `S` on the finitely
generated modules over an `S`-algebra `A`: an `S`-module `V` takes an `A`-module `M` to its tensor
product with `V` over `S`, on which `A` acts through `M`.

See more: standard notion (modules over an algebra as a module category over the modules over the ground ring)
Convention: the tensor product is written `M ⊗ V`. -/
@[implicit_reducible]
noncomputable def leftAction : MonoidalLeftAction (FGModuleCat.{w} S) (FGModuleCat.{w} A) where
  actionObj V M := tensor M V
  actionHom g f := tensorMap f g
  actionHomRight V _ _ f := tensorMap f (𝟙 V)
  actionHomLeft g M := tensorMap (𝟙 M) g
  actionAssocIso V W M :=
    (AlgebraTensorModule.congr (.refl A M) (TensorProduct.comm S V W) ≪≫ₗ
      (AlgebraTensorModule.assoc S S A M W V).symm ≪≫ₗ
      AlgebraTensorModule.congr (tensorEquiv M W) (.refl S V) :
        tensor M (V ⊗ W) ≃ₗ[A] tensor (tensor M W) V).toFGModuleCatIso
  actionUnitIso M :=
    ((tensorEquiv M (𝟙_ _)).symm ≪≫ₗ AlgebraTensorModule.rid S A M).toFGModuleCatIso
  actionHom_def _ _ := hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  actionHomRight_id _ _ := hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  id_actionHomLeft _ _ := hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  actionHom_comp _ _ _ _ := hom_ext <| ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  actionAssocIso_hom_naturality _ _ _ :=
    hom_ext <| ext_left fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  actionUnitIso_hom_naturality f :=
    hom_ext <| ext_left fun m => AddMonoidHom.ext fun _ => map_smul f.hom.hom _ m
  whiskerLeft_actionHomLeft _ _ _ _ _ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hom_ext <| ext_left fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  whiskerRight_actionHomLeft _ _ _ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hom_ext <| ext_left fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  associator_actionHom _ _ _ _ := hom_ext <|
    ext_left fun _ => ext_right fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
  leftUnitor_actionHom _ _ := hom_ext <|
    ext_left fun m => ext_left fun s => AddMonoidHom.ext fun v => (smul_tmul s m v).symm
  rightUnitor_actionHom _ _ := hom_ext <|
    ext_left fun m => ext_left fun v => AddMonoidHom.ext fun s => (smul_tmul s m v).symm

end Action

section Bimodule

variable (S T : Type w) [CommRing S] [CommRing T] (A : Type w) [Ring A] [Algebra S A]
  [Algebra T A]

private instance (M : FGModuleCat.{w} A) : SMulCommClass S T M where
  smul_comm s t m := by
    change algebraMap S A s • algebraMap T A t • m = algebraMap T A t • algebraMap S A s • m
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- The exchange of the factors from `S` and from `T`. -/
private noncomputable def exchange (V : FGModuleCat.{w} S) (M : FGModuleCat.{w} A)
    (W : FGModuleCat.{w} T) : tensor (tensor M V) W ≅ tensor (tensor M W) V :=
  (AlgebraTensorModule.congr (tensorEquiv M V).symm (.refl T W) ≪≫ₗ
    AlgebraTensorModule.rightComm T S A M V W ≪≫ₗ
    AlgebraTensorModule.congr (tensorEquiv M W) (.refl S V) :
      tensor (tensor M V) W ≃ₗ[A] tensor (tensor M W) V).toFGModuleCatIso

/-- The finitely generated modules over a ring `A` that is an algebra over two commutative rings
`S` and `T`, as a bimodule category: the `S`-modules act from the left and the `T`-modules from
the right, by the tensor products over `S` and over `T`, and the middle associator
`(V ⊗ M) ⊗ W ≅ V ⊗ (M ⊗ W)` is the canonical isomorphism.

See more: standard notion (modules over an algebra as a bimodule category over those of two ground rings)
See more: egno-tensor-categories p.150
Convention: this is one bimodule category; the page defines what a bimodule category is. -/
@[implicit_reducible]
noncomputable def bimoduleCategory :
    letI := leftAction S A
    letI := leftAction T A
    letI := TensorCat.braidedRightAction (FGModuleCat.{w} T) (FGModuleCat.{w} A)
    TensorCat.BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) (FGModuleCat.{w} A) :=
  letI := leftAction S A
  letI := leftAction T A
  letI := TensorCat.braidedRightAction (FGModuleCat.{w} T) (FGModuleCat.{w} A)
  { middleAssocIso := exchange S T A
    middleAssocIso_hom_naturality := fun _ _ _ => hom_ext <|
      ext_right fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
    pentagon_left := fun _ _ _ _ => hom_ext <|
      ext_right fun _ => ext_left fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
    pentagon_right := fun V M W W' =>
      (cancel_epi (exchange S T A V M (W ⊗ W')).inv).1 <| hom_ext <|
        ext_right fun _ => ext_left fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
    triangle_left := fun _ _ => hom_ext <|
      ext_right fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl
    triangle_right := fun _ _ => hom_ext <|
      ext_right fun _ => ext_left fun _ => AddMonoidHom.ext fun _ => rfl }

end Bimodule

end Published2.ScalarAction
