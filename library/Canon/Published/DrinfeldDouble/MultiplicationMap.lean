/-
The multiplication map of the Drinfeld double of a finite-dimensional Hopf algebra.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra

/-!
# The multiplication map of the Drinfeld double

The Drinfeld double `D(H)` of a finite-dimensional Hopf algebra `H` contains `H` and its dual `H*`
as subalgebras. `Published.DrinfeldDouble.multiplicationMap` multiplies an element of `H` with a
linear form, in this order. It is a linear isomorphism `H ⊗ H* ≃ D(H)`, so `D(H)` factorises into
the two subalgebras.
-/

open TensorProduct

namespace Published.DrinfeldDouble

/-- The *multiplication map* `H ⊗ H* → D(H)` of the Drinfeld double of a finite-dimensional Hopf
algebra `H`: the linear map that sends `h ⊗ f` to the product `h f = (1 ⊗ h) (f ⊗ 1)` of the
element `h ∈ H` and the linear form `f ∈ H*` in the double.

See more: egno-tensor-categories p.182 -/
noncomputable def multiplicationMap (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : H ⊗[k] Hopf.Dual k H →ₗ[k] Hopf.DrinfeldDouble k H :=
  LinearMap.mul' k (Hopf.DrinfeldDouble k H) ∘ₗ
    TensorProduct.map (Hopf.DrinfeldDouble.inr k H) (Hopf.DrinfeldDouble.inl k H)

end Published.DrinfeldDouble
