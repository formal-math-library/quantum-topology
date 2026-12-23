/-
The Drinfeld–Reshetikhin map of a quasitriangular Hopf algebra.
-/
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Drinfeld–Reshetikhin map

Let `R` be the universal R-matrix of a quasitriangular Hopf algebra `A`. The product `R₂₁ R`, the
double braiding, turns linear forms on `A` into elements of `A`. The quantum trace in a
representation becomes a central element of `A` in this way.

## Main definitions

* `Published2.Quasitriangular.drinfeldMap`: the map `f ↦ (id ⊗ f)(R₂₁ R)`.
-/

namespace Published2.Quasitriangular

open TensorProduct

/-- The **Drinfeld–Reshetikhin map** of a Hopf algebra `A` with universal R-matrix `R`: the linear
map `f ↦ (id ⊗ f)(R₂₁ R)` from the linear forms on `A` to `A`, where `R₂₁` is `R` with its two
factors exchanged. For `R = ∑ aᵢ ⊗ bᵢ` the image of `f` is `∑ f(aᵢ bⱼ) bᵢ aⱼ`.

See more: egno-tensor-categories p.216
Convention: the linear form is applied to the second factor, as on the cited page; other sources apply it to the first one, which gives this map for `R₂₁` in place of `R`. The formula uses no law of `R`, so `R` may be any two-tensor of any algebra. -/
noncomputable def drinfeldMap (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (R : A ⊗[k] A) : Module.Dual k A →ₗ[k] A where
  toFun f := TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R))
  map_add' f g := by rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  map_smul' c f := by rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply]

end Published2.Quasitriangular
