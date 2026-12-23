import Canon.Published3.CharacterStack.FreeEquivariantModule
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The universal property of free equivariant modules

An equivariant map from `A ⊗ V` to an equivariant module `M` is determined by its values on `V`,
which form a map of representations from `V` to `M`.

## Main definition

* `Published3.EquivariantModule.freeAdjunction`: the functor `V ↦ A ⊗ V` is left adjoint to the
  forgetful functor.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace Published3.EquivariantModule

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The **adjunction between free equivariant modules and representations**: the functor `V ↦ A ⊗ V`
is left adjoint to the functor that forgets the action of `A` on an equivariant module. A map `f` of
representations from `V` to `M` corresponds to the equivariant map `a ⊗ v ↦ a f(v)` from `A ⊗ V`
to `M`.  The unit is `v ↦ 1 ⊗ v` and the counit is the action `a ⊗ m ↦ a m`.

Original citation: Thomason, Equivariant algebraic K-theory.
See more: standard notion (free equivariant modules; Stacks Project, chapter Groupoid Schemes, Definition
39.12.1; Nuss, Wambst, Non-abelian Hopf cohomology, arXiv:math/0511712, Section 0 (after Thomason,
1987))
Convention: the group is an affine group scheme `Spec H` over a field, and its action on `Spec A` is a coaction `A → A ⊗ H` that is a map of algebras. -/
def freeAdjunction (hP : P.IsAlgebraCoaction) : free hP ⊣ forget P :=
  .mkOfUnitCounit
    { unit.app V := Comod.ofHom (TensorProduct.mk k A V.carrier 1) <| LinearMap.ext fun v =>
        (congrArg (fun z => Comod.mulTensor k A V.carrier H (z ⊗ₜ V.coact v)) hP.coact_one).trans
          (RightComodule.mulTensor_one _)
      unit.naturality _ _ _ := rfl
      counit.app M := ⟨(LinearMap.id : M.comod.carrier →ₗ[k] M.comod.carrier).liftBaseChange A,
        TensorProduct.ext' fun a m =>
          (M.coact_smul a m).trans (RightComodule.rTensor_mulTensor _ _).symm⟩
      counit.naturality M N f := RightComodule.EquivariantModule.Hom.ext <|
        TensorProduct.AlgebraTensorModule.ext fun (a : A) (m : M.comod.carrier) =>
          ((f : RightComodule.EquivariantModule.Hom M N).toLinearMap.map_smul a m).symm
      left_triangle := NatTrans.ext <| funext fun V => RightComodule.EquivariantModule.Hom.ext <|
        TensorProduct.AlgebraTensorModule.ext fun (a : A) (v : V.carrier) =>
          (TensorProduct.smul_tmul' a 1 v).trans (congrArg (· ⊗ₜ v) (mul_one a))
      right_triangle := NatTrans.ext <| funext fun M => Comod.hom_ext <| LinearMap.ext
        fun (m : M.comod.carrier) => one_smul A m }

end Published3.EquivariantModule
