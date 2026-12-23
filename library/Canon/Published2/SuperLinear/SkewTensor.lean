/-
The skew-symmetric tensors of degree two on a super vector space.
-/
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super

/-!
# Skew-symmetric tensors on a super vector space

A tensor `x` in `V ⊗ V`, for a super vector space `V`, is skew-symmetric in the graded sense when
the exchange of the two factors with the sign `(-1)^(|u||v|)` sends `x` to `-x`.  On even vectors
this is the ordinary skew-symmetry, on odd vectors it is symmetry.

## Main definitions

* `Published2.SuperLinear.skewTensors 𝒱`: the skew-symmetric tensors in `V ⊗ V`.
-/

open scoped TensorProduct

namespace Published2.SuperLinear

/-- The **skew-symmetric tensors** of degree two on a super vector space `V` with even part `𝒱 0`
and odd part `𝒱 1`: the tensors `x` with `S x = -x`, where `S` exchanges the factors with the rule
of signs, `S (u ⊗ v) = (-1)^(|u||v|) v ⊗ u`.  In a basis of homogeneous vectors of degrees `|a|`
this says `x_ba = -(-1)^(|a||b|) x_ab`.

See more: standard textbooks
Convention: over a field of characteristic two these are the symmetric tensors. -/
def skewTensors {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (𝒱 : ZMod 2 → Submodule K V)
    [DirectSum.Decomposition 𝒱] : Submodule K (V ⊗[K] V) :=
  LinearMap.eqLocus (TensorProduct.superSwap 𝒱).toLinearMap (-LinearMap.id)

end Published2.SuperLinear
