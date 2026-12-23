/-
The partial supertrace of an operator on a tensor product.
-/
import Canon.LieSuper.Supertrace
import Canon.RepresentationTheory.QuantumGroup.YangBaxter

/-!
# The partial supertrace

An operator on `V ⊗ W`, where `V` is a super vector space, has a partial supertrace over the factor
`V`, an operator on `W`.  In a basis of `V` of homogeneous vectors it is the sum of the diagonal
blocks at the even basis vectors minus the sum of those at the odd ones.

## Main definitions

* `Published2.SuperLinear.partialSupertrace part h W`: the partial supertrace over the first factor.
-/

open scoped TensorProduct

namespace Published2.SuperLinear

/-- The **partial supertrace** over the first factor of an operator on `V ⊗ W`, for a super vector
space `V` with even part `part 0` and odd part `part 1`: the linear map from the operators on
`V ⊗ W` to the operators on `W` that sends `f ⊗ g` to `str f • g`.

See more: standard textbooks
Convention: over any commutative ring, for finitely generated modules, `V` free and `W` projective; `f ⊗ g` sends `v ⊗ w` to `f v ⊗ g w` without a sign, which for operators of even degree is also the rule of signs. -/
noncomputable def partialSupertrace {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (part : ZMod 2 → Submodule R V)
    (h : IsCompl (part 0) (part 1)) (W : Type*) [AddCommGroup W] [Module R W]
    [Module.Projective R W] [Module.Finite R W] : Module.End R (V ⊗[R] W) →ₗ[R] Module.End R W :=
  LinearMap.partialTrace R W V ∘ₗ (TensorProduct.comm R V W).conj.toLinearMap ∘ₗ
    LinearMap.mulLeft R ((LieSuper.parityOperator part h).rTensor W)

end Published2.SuperLinear
