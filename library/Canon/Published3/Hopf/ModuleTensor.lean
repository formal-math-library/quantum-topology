import Canon.RingTheory.Bialgebra.ExtAlgebra

/-!
# The tensor product of modules over a bialgebra

Over a bialgebra `H` the tensor product `N ⊗ M` of two modules over the ground field is a module,
on which `H` acts through its comultiplication.  It is a functor of both modules.

## Main definitions

* `Published3.moduleTensoringRight k H`: the functor `M ↦ (- ⊗ M)`.
-/

noncomputable section

universe u

namespace Published3

open CategoryTheory
open scoped TensorProduct ModuleCat

section Maps

variable (k : Type u) {H : Type u} [Field k] [Ring H] [Bialgebra k H] (N : ModuleCat.{u} H)
  {M M' : ModuleCat.{u} H} (g : M ⟶ M')

/-- The map `id ⊗ g` commutes with the action through the comultiplication. -/
theorem lTensor_comp_tensorRep (a : H) :
    (g.hom.restrictScalars k).lTensor N ∘ₗ
        Hopf.tensorRep (Algebra.lsmul k k N) (Algebra.lsmul k k M) a =
      Hopf.tensorRep (Algebra.lsmul k k N) (Algebra.lsmul k k M') a ∘ₗ
        (g.hom.restrictScalars k).lTensor N := by
  simp only [Hopf.tensorRep, AlgHom.comp_apply]
  generalize Bialgebra.comulAlgHom k H a = t
  induction t with
  | zero => simp
  | tmul b c => exact TensorProduct.ext' fun n m => by simp [Module.endTensorEndAlgHom_apply]
  | add t t' h h' => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, h, h']

/-- The map `id ⊗ g : N ⊗ M ⟶ N ⊗ M'` of modules over the bialgebra. -/
def moduleWhiskerLeft : Bialgebra.tensorObj k N M ⟶ Bialgebra.tensorObj k N M' :=
  ModuleCat.ofHom (X := Bialgebra.TensorCarrier k N M) (Y := Bialgebra.TensorCarrier k N M')
    { toFun := (g.hom.restrictScalars k).lTensor N
      map_add' := map_add ((g.hom.restrictScalars k).lTensor N)
      map_smul' := fun a x => LinearMap.congr_fun (lTensor_comp_tensorRep k N g a) x }

end Maps

variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

/-- The **tensor product of modules over a bialgebra** `H` over the field `k`, as a functor of both
factors.  It sends a module `M` to the functor `- ⊗ M`, and a map `g : M → M'` of modules to the
natural transformation `- ⊗ M → - ⊗ M'` with the components `id ⊗ g`.  The bialgebra acts on the
tensor product `N ⊗ M` over `k` through its comultiplication.

See more: egno-tensor-categories p.109 -/
def moduleTensoringRight : ModuleCat.{u} H ⥤ ModuleCat.{u} H ⥤ ModuleCat.{u} H where
  obj M := Bialgebra.tensorRightFunctor k M
  map g :=
    { app := fun N => moduleWhiskerLeft k N g
      naturality := fun N N' f => by
        ext x
        exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
          (LinearMap.rTensor_comp_lTensor _ _ _).symm) x }
  map_id M := by
    ext N x
    exact LinearMap.congr_fun (LinearMap.lTensor_id (R := k) N M) x
  map_comp f g := by
    ext N x
    exact LinearMap.congr_fun
      (LinearMap.lTensor_comp N (g.hom.restrictScalars k) (f.hom.restrictScalars k)) x

end Published3
