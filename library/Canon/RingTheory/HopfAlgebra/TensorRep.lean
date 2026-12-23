import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The tensor product of two representations of a Hopf algebra

A representation of a Hopf algebra `G` over a field `k` on a vector space `V` is an algebra
homomorphism `τ : G →ₐ[k] Module.End k V`. Two representations `τ` on `V` and `τ'` on `V'` have
a tensor product `HopfAlgebra.tensorRep τ τ'` on `V ⊗ V'`: an element `ξ` acts by
`(τ ⊗ τ') (Δ ξ)`, where `Δ` is the coproduct of `G`.
-/

open scoped TensorProduct

namespace HopfAlgebra

variable {k G V V' : Type*} [Field k] [Ring G] [HopfAlgebra k G]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- The tensor product `τ ⊠ τ'` of two representations `τ : G → End(V)` and `τ' : G → End(V')`
of a Hopf algebra `G` over a field `k`: the representation of `G` on `V ⊗ V'` in which `ξ` acts
by `(τ ⊗ τ') (Δ ξ)`. Here `Δ : G → G ⊗ G` is the coproduct, `τ ⊗ τ' : G ⊗ G → End(V) ⊗ End(V')`
is the tensor product of the two maps, and `End(V) ⊗ End(V')` acts on `V ⊗ V'` factor by factor
(`f ⊗ f'` sends `v ⊗ v'` to `f v ⊗ f' v'`). So if `Δ ξ = ∑ aᵢ ⊗ bᵢ`, then `ξ` sends `v ⊗ v'` to
`∑ τ(aᵢ) v ⊗ τ'(bᵢ) v'`.

See more: alekseev-grosse-schomerus-i p.17 -/
noncomputable def tensorRep (τ : G →ₐ[k] Module.End k V) (τ' : G →ₐ[k] Module.End k V') :
    G →ₐ[k] Module.End k (V ⊗[k] V') :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := V')).comp
    ((Algebra.TensorProduct.map τ τ').comp (Bialgebra.comulAlgHom k G))

end HopfAlgebra
