/-
The adjunction of tensor products and internal homs of modules over a Hopf algebra.
-/
import Canon.Lemmas.Links3.Hopf.TensorObj
import Canon.Published3.Hopf.ModuleHom

/-!
# The adjunction of tensor products and internal homs

For a module `M` over a Hopf algebra the functor `Hom(M, -)` is right adjoint to `- ⊗ M`.

## Main definitions

* `Published3.tensorHomAdjunction k M`: the adjunction, whose counit is the evaluation
  `Hom(M, N) ⊗ M ⟶ N`.
-/

noncomputable section

universe u

namespace Published3

open Bialgebra CategoryTheory TensorProduct
open scoped ModuleCat

variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- The **adjunction** of the tensor product `- ⊗ M` and the internal hom `Hom(M, -)` of modules
over a Hopf algebra.  Its counit is the evaluation `Hom(M, N) ⊗ M ⟶ N`, `f ⊗ m ↦ f m`, and its unit
`X ⟶ Hom(M, X ⊗ M)` sends `x` to `m ↦ x ⊗ m`.

See more: mpsw-cohomology-finite-dimensional p.14
Convention: `k` is a field, where the source also allows commutative rings. -/
def tensorHomAdjunction (M : ModuleCat.{u} H) : tensorRightFunctor k M ⊣ moduleHom k M where
  unit.app X :=
    let F : X →ₗ[k] M →ₗ[k] tensorObj k X M :=
      (TensorProduct.mk k X M).compr₂ (tensorObjEquiv X M).toLinearMap
    have hF : Hopf.IsRepHom (Hopf.tensorRep (moduleRep X) (moduleRep M))
        (moduleRep (tensorObj k X M)) (TensorProduct.lift F) := by
      rw [show TensorProduct.lift F = (tensorObjEquiv X M).toLinearMap from
        TensorProduct.ext' fun _ _ => rfl]
      exact fun _ => rfl
    ModuleCat.ofHom (X := X) (Y := ModuleHom k M (tensorObj k X M))
      { toFun := F
        map_add' := map_add F
        map_smul' := fun a x => LinearMap.congr_fun ((isRepHom_lift_iff _ _ _ F).1 hF a) x }
  unit.naturality X Y g := rfl
  counit.app N :=
    ModuleCat.ofHom (X := TensorCarrier k ((moduleHom k M).obj N) M) (Y := N)
      { toFun := TensorProduct.lift (moduleHomEquiv M N).toLinearMap
        map_add' := map_add (TensorProduct.lift (moduleHomEquiv M N).toLinearMap)
        map_smul' := fun a z => LinearMap.congr_fun ((isRepHom_lift_iff
          (moduleRep ((moduleHom k M).obj N)) (moduleRep M) (moduleRep N)
            (moduleHomEquiv M N).toLinearMap).2 (fun _ => rfl) a) z }
  counit.naturality N N' g := tensorObj_hom_ext fun f m => rfl
  left_triangle_components X := tensorObj_hom_ext fun x m => rfl
  right_triangle_components N := rfl

end Published3
