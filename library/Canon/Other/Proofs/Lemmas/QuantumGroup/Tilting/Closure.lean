import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTensor

/-!
# Tilting modules are closed under tensor products and duals

In finite type, at every parameter, tensor products keep Weyl filtrations, as two Weyl modules
have a filtered product and filtrations extend along exact sequences. So the tilting modules of
type one form a monoidal subcategory closed under duals.

## Main statements

* `Canon.LusztigSpecialisation.hasWeylFiltration_tensor_of_isFiniteType`
* `Canon.LusztigSpecialisation.tiltingModules_isMonoidal`
* `Canon.LusztigSpecialisation.tiltingModules_isClosedUnderRightDuals`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

/-- In finite type the tensor product of modules with Weyl filtrations has a Weyl filtration, at
every parameter. -/
theorem hasWeylFiltration_tensor_of_isFiniteType (hD : D.IsFiniteType)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : HasWeylFiltration D ζ X)
    (hY : HasWeylFiltration D ζ Y) :
    HasWeylFiltration D ζ (X ⊗ Y : FinDimModule k _) := by
  refine induction_weylFiltration_of
    (P := fun A => HasWeylFiltration D ζ (A ⊗ Y : FinDimModule k _))
    (finite_weylModule_of_isFiniteType hD) (fun A hA => hasWeylFiltration_of_subsingleton
      (inferInstanceAs (Subsingleton (A ⊗[k] Y))))
    (fun A B C f g hf hg hfg hA hC => HasWeylFiltration.of_exact (f := rTensorMap f Y)
      (g := rTensorMap g Y)
      (Module.Flat.rTensor_preserves_injective_linearMap (f.restrictScalars k) hf)
      (LinearMap.rTensor_surjective Y (g := g.restrictScalars k) hg)
      (rTensor_exact Y (f := f.restrictScalars k) (g := g.restrictScalars k) hfg hg) hA hC)
    (fun n => ?_) hX
  exact induction_weylFiltration_of
    (P := fun B => HasWeylFiltration D ζ (weylModuleObject D ζ hD n ⊗ B : FinDimModule k _))
    (finite_weylModule_of_isFiniteType hD) (fun B hB => hasWeylFiltration_of_subsingleton
      (inferInstanceAs (Subsingleton (weylModuleObject D ζ hD n ⊗[k] B))))
    (fun A B C f g hf hg hfg hA hC => HasWeylFiltration.of_exact
      (f := lTensorMap (weylModuleObject D ζ hD n) f) (g := lTensorMap
        (weylModuleObject D ζ hD n) g)
      (Module.Flat.lTensor_preserves_injective_linearMap (f.restrictScalars k) hf)
      (LinearMap.lTensor_surjective _ (g := g.restrictScalars k) hg)
      (lTensor_exact _ (f := f.restrictScalars k) (g := g.restrictScalars k) hfg hg) hA hC)
    (fun m => hasWeylFiltration_weylTensorObject (n := n) (m := m) hD) hY

/-- In finite type tilting modules of type one are closed under tensor products, at every
parameter. -/
theorem tiltingModules_isMonoidal (hD : D.IsFiniteType) :
    (tiltingModules D ζ).IsMonoidal :=
  tiltingModules_isMonoidal_of hD (finite_weylModule_of_isFiniteType hD)
    fun _ _ hX hY => hasWeylFiltration_tensor_of_isFiniteType hD hX hY

/-- In finite type tilting modules of type one are closed under duals, at every parameter. -/
theorem tiltingModules_isClosedUnderRightDuals (hD : D.IsFiniteType) :
    IsClosedUnderRightDuals (tiltingModules D ζ) :=
  tiltingModules_isClosedUnderRightDuals_of hD (finite_weylModule_of_isFiniteType hD)

end Canon.LusztigSpecialisation

end
