/-
Eichler transformations as automorphisms of a symplectic module.
-/
import Canon.Lemmas.Links3.LinearAlgebra.EichlerTransformation

/-!
# The automorphisms given by Eichler transformations

When the form `ω` is alternating and the vector `r` is orthogonal to `a`, the Eichler transformation
is an automorphism which preserves `ω` and fixes `a`.  These automorphisms form a group, the
unipotent radical of the stabiliser of `a` in the symplectic group.

## Main definition

* `Published3.eichlerEquiv hω h k`: this automorphism.
-/

namespace Published3

/-- The **Eichler transformation** `v ↦ v + ω(a, v) (k a + r) + ω(r, v) a` as an automorphism of a
module with an alternating form `ω`, for a vector `r` orthogonal to `a` and a scalar `k`. It
preserves `ω`, fixes `a` and acts trivially on the vectors orthogonal to `a` modulo `a`: it belongs
to the unipotent radical of the stabiliser of `a`, which is a Heisenberg group.

See more: standard notion (Eichler transformations of symplectic modules)
Convention: the form need not be unimodular; the automorphism is the transformation itself, and its inverse belongs to `-r` and `-k`. -/
def eichlerEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} (hω : ω.IsAlt) {a r : M} (h : ω a r = 0) (k : R) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (eichlerTransformation ω a r k) (eichlerTransformation ω a (-r) (-k))
    (eichlerTransformation_comp_neg hω h k) <| by
      have := eichlerTransformation_comp_neg hω (r := -r) (by rw [map_neg, h, neg_zero]) (-k)
      rwa [neg_neg, neg_neg] at this

end Published3
