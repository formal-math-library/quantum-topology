/-
Operators on a tensor product given by a matrix with entries in an algebra.
-/
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The action of `End W ⊗ X` on `W ⊗ M`

An element of `End W ⊗ X`, such as a matrix of L-operators, becomes an operator on `W ⊗ M` once
`X` is represented on `M`.

## Main definitions

* `Hopf.actOn`: the algebra homomorphism `End W ⊗ X → End (W ⊗ M)` of a representation of `X`.
-/

open TensorProduct

noncomputable section

namespace Hopf

variable (k : Type*) [CommRing k] (W : Type*) [AddCommGroup W] [Module k W] (X : Type*) [Ring X]
  [Algebra k X]

/-- The endomorphism of `W ⊗ M` given by an element of `End W ⊗ X` and a representation of `X`
on `M`: the first leg acts on `W`, the second on `M`.

See more: jordan-quantum-d-modules p.12
Convention: `W` is written on the left of `M`; the source numbers the factors from the right, with `M` at index 0. -/
def actOn {M : Type*} [AddCommGroup M] [Module k M] (α : X →ₐ[k] Module.End k M) :
    Module.End k W ⊗[k] X →ₐ[k] Module.End k (W ⊗[k] M) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W)) α)

end Hopf

end
