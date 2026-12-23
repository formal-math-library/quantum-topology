/-
The Drinfeld map of a quasitriangular Hopf algebra.
-/
import Canon.Hopf.Quasitriangular
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The Drinfeld map

A universal R-matrix `R` of a Hopf algebra `A` gives a linear map from the dual of `A` to `A`, the
contraction of the first leg of `R₂₁ R`.  The Hopf algebra is factorizable when this map is an
isomorphism.

## Main definition

* `Published3.drinfeldMap k R`: the linear map `f ↦ (f ⊗ id)(R₂₁ R)`.
-/

open TensorProduct

namespace Published3

/-- The **Drinfeld map** of a Hopf algebra `A` over `k` with universal R-matrix `R`: the linear map
from the dual of `A` to `A` that sends a linear form `f` to `(f ⊗ id)(R₂₁ R)`, where `R₂₁` is the
flip of `R`.  For `R = ∑ᵢ αᵢ ⊗ βᵢ` this is `∑ᵢⱼ f(βᵢ αⱼ) αᵢ βⱼ`.

Convention: the form is applied to the first leg of `R₂₁ R`, and to every linear form on `A`, not only to those of the restricted dual; some sources apply the form to the second leg.

See more: bzbj-integrating-quantum-groups p.43 -/
noncomputable def drinfeldMap (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (R : A ⊗[k] A) : Module.Dual k A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ
    (LinearMap.rTensorHom A).flip (TensorProduct.comm k A A R * R)

end Published3
