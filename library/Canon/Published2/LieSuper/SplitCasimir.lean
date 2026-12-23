/-
The split Casimir operator of a metrized Lie superalgebra.
-/
import Canon.LieSuper.Supertrace
import Canon.LieSuper.WeightSystem

/-!
# The split Casimir operator

The Casimir tensor `∑ e_i ⊗ e_i^*` of a metrized Lie superalgebra `g` acts on the tensor product of
two representations `V` and `W` of `g`, the factor `e_i` on `V` and the factor `e_i^*` on `W`.  As
`e_i^*` passes the vector of `V`, there is a sign when both are odd.

## Main definitions

* `Published2.LieSuper.splitCasimir hB h ρ σ`: this operator on `V ⊗ W`.
-/

namespace Published2.LieSuper

open scoped TensorProduct
open _root_.LieSuper _root_.LieSuper.universalWeightSystem

/-- The **split Casimir operator** of a finite-dimensional Lie superalgebra `g`, metrized by a form
`B`, on the tensor product `V ⊗ W` of two representations `ρ` and `σ`, where `V` is the sum of its
even part `part 0` and its odd part `part 1`.  In a homogeneous basis `e_i` of `g` with dual basis
`e_i^*`, so that `B (e_i^*) (e_j)` is `1` for `i = j` and `0` otherwise, it sends `v ⊗ w` to the sum
of the tensors `(-1)^(|e_i| |v|) ρ(e_i) v ⊗ σ(e_i^*) w`.  On `g ⊗ g` it is the operator given by the
adjoint action on both factors.

See more: standard textbooks
Convention: left dual basis, the choice for which the operator commutes with `g` when there are odd elements; a homogeneous basis is chosen and does not matter; of the two actions only the linearity is used. -/
noncomputable def splitCasimir {K L V W : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (hB : g.IsMetrized B)
    {part : ZMod 2 → Submodule K V} (h : IsCompl (part 0) (part 1))
    (ρ : L →ₗ[K] Module.End K V) (σ : L →ₗ[K] Module.End K W) : Module.End K (V ⊗[K] W) :=
  ∑ i, TensorProduct.map (ρ (homogeneousBasis g i) * parityOperator part h ^ i.1.val)
    (σ (B.dualBasis hB.nondegenerate (homogeneousBasis g) i))

end Published2.LieSuper
