import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Contraction

/-!
# The endomorphism of a tensor

A bilinear form on a module `V`, such as an invariant form of a Lie algebra, turns the tensors in
`V ⊗ V` into endomorphisms of `V`. For classical r-matrices this is the passage from solutions of
the Yang–Baxter equation to linear operators.

## Main definitions

* `Published.Lie.tensorOperator B r`: the endomorphism of `V` given by the tensor `r` and the
  form `B`.
-/

open TensorProduct

namespace Published.Lie

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The endomorphism of `V` that a tensor `r = ∑ aᵢ ⊗ bᵢ` in `V ⊗ V` and a bilinear form `B` give:
`x ↦ ∑ B(aᵢ, x) bᵢ`.

See more: standard textbooks
Convention: the form is evaluated on the first factor of the tensor. For a nondegenerate form with Casimir tensor `Ω` the endomorphism `f` of `r` is then the one with `r = (1 ⊗ f)(Ω)`. -/
noncomputable def tensorOperator (B : LinearMap.BilinForm K V) : V ⊗[K] V →ₗ[K] Module.End K V :=
  dualTensorHom K V V ∘ₗ B.rTensor V

end Published.Lie
