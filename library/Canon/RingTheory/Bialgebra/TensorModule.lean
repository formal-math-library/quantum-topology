import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

universe u v w

open CategoryTheory TensorProduct

open scoped ModuleCat

namespace Bialgebra

variable (K : Type u) [Field K] {A : Type v} [Ring A] [Bialgebra K A]

noncomputable def tensorAction (V M : ModuleCat.{w} A) : A →ₐ[K] Module.End K (V ⊗[K] M) :=
  (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)).comp <|
    (Algebra.TensorProduct.map (Algebra.lsmul K K V) (Algebra.lsmul K K M)).comp (comulAlgHom K A)

def TensorObj (V M : ModuleCat.{w} A) : Type w := V ⊗[K] M

namespace TensorObj

variable (V M : ModuleCat.{w} A)

instance instAddCommGroup : AddCommGroup (TensorObj K V M) :=
  inferInstanceAs (AddCommGroup (V ⊗[K] M))

noncomputable instance instModule : Module A (TensorObj K V M) :=
  Module.compHom (V ⊗[K] M) (tensorAction K V M).toRingHom

def equiv : V ⊗[K] M ≃+ TensorObj K V M := AddEquiv.refl _

end TensorObj

noncomputable def tensoringFunctor (V : ModuleCat.{w} A) : ModuleCat.{w} A ⥤ ModuleCat.{w} A where
  obj M := ModuleCat.of A (TensorObj K V M)
  map {M N} f := ModuleCat.ofHom
    { toFun := fun t => ((f.hom.restrictScalars K).lTensor V) t
      map_add' := map_add ((f.hom.restrictScalars K).lTensor V)
      map_smul' := fun a t => by
        have key : ∀ x : A ⊗[K] A, ((f.hom.restrictScalars K).lTensor V).comp
            (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)
              (Algebra.TensorProduct.map (Algebra.lsmul K K V) (Algebra.lsmul K K M) x)) =
            (Module.endTensorEndAlgHom (R := K) (S := K) (A := K)
              (Algebra.TensorProduct.map (Algebra.lsmul K K V) (Algebra.lsmul K K N) x)).comp
              ((f.hom.restrictScalars K).lTensor V) := by
          intro x
          induction x using TensorProduct.induction_on with
          | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
          | tmul a b =>
            ext v m
            simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
              AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self, curry_apply,
              LinearMap.coe_comp, Function.comp_apply, AlgebraTensorModule.map_tmul,
              Algebra.lsmul_coe, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars, map_smul]
          | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
        exact LinearMap.congr_fun (key (comulAlgHom K A a)) t }
  map_id M := ModuleCat.hom_ext <| DFunLike.ext _ _ fun t => by
    change (((𝟙 M : M ⟶ M).hom.restrictScalars K).lTensor V) t = t
    simp only [ModuleCat.hom_id, LinearMap.restrictScalars_id, LinearMap.lTensor_id,
      LinearMap.id_coe]
    rfl
  map_comp f g := ModuleCat.hom_ext <| DFunLike.ext _ _ fun t => by
    change (((f ≫ g).hom.restrictScalars K).lTensor V) t =
      ((g.hom.restrictScalars K).lTensor V) (((f.hom.restrictScalars K).lTensor V) t)
    simp only [ModuleCat.hom_comp, LinearMap.restrictScalars_comp, LinearMap.lTensor_comp,
      LinearMap.coe_comp]
    rfl

end Bialgebra
