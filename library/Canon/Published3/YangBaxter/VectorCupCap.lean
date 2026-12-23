import Canon.YangBaxter.VectorRep
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The cup and the cap of the vector representations

The vector representation `V` of the quantum group of `so_N` or `sp_N` is dual to itself: there are
an invariant tensor in `V ⊗ V`, the cup, and an invariant form on it, the cap.

## Main definitions

* `Published3.vectorCup`, `Published3.vectorCap`: the cup and the cap.
* `Published3.vectorCupCap`: the operator on `V ⊗ V` that is the cap followed by the cup.
-/

open TensorProduct

namespace Published3

variable {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : K)

/-- The cup of the vector representation: the invariant tensor `∑ γ_i e_{i'} ⊗ e_i`, where `i'` is
the index opposite to `i` and the `γ_i` are the coefficients `YangBaxter.vectorWeight ε N q`. -/
noncomputable def vectorCup : (Fin N → K) ⊗[K] (Fin N → K) :=
  ∑ i, YangBaxter.vectorWeight ε N q i • (Pi.single (Fin.rev i) 1 ⊗ₜ[K] Pi.single i 1)

/-- The cap of the vector representation: the invariant form with the value `γ_i⁻¹` on
`e_i ⊗ e_{i'}` and `0` on the other tensors `e_i ⊗ e_j`. -/
noncomputable def vectorCap : (Fin N → K) ⊗[K] (Fin N → K) →ₗ[K] K :=
  ∑ i, (YangBaxter.vectorWeight ε N q i)⁻¹ •
    TensorProduct.lid K K ∘ₗ TensorProduct.map (LinearMap.proj i) (LinearMap.proj (Fin.rev i))

/-- The operator `e = ι ∘ π` on `V ⊗ V`, the cap followed by the cup, for the vector representation
`V` of the quantum group of the orthogonal Lie algebra `so_N` (`ε = 1`) or of the symplectic Lie
algebra `sp_N` (`ε = -1`, `N` even).  It sends `e_a ⊗ e_{a'}` to `∑_d (γ_d / γ_a) e_{d'} ⊗ e_d` and
the other tensors `e_a ⊗ e_b` to `0`, and it is the operator with
`σ - σ⁻¹ = (q - q⁻¹) (1 - e)` for the braiding `σ` of `V ⊗ V`.

See more: tuba-wenzl-braided p.17
Convention: the object `X` of the source is `V`, in the category of modules over the quantum group; the basis, the coefficients `γ_i` and the braiding are those of `YangBaxter.vectorBraiding`; for `ε = -1` and odd `N`, and for `q = 0`, the value has no meaning. -/
noncomputable def vectorCupCap : Module.End K ((Fin N → K) ⊗[K] (Fin N → K)) :=
  (vectorCap ε N q).smulRight (vectorCup ε N q)

end Published3
