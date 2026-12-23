import Canon.QuantumGroup.QuantumDeformation
import Canon.Lemmas.Lie.WeightDecomposition

/-!
# Weight operators of a quantum deformation

Let `𝔤` be a semisimple complex Lie algebra with Chevalley generators `h i`, `e i`, `f i`, the
`h i` spanning the Cartan subalgebra `𝔥`, and let `V` be a `𝔤`-module of finite dimension that is
the sum of its weight spaces `V_μ`, `μ` a linear form on `𝔥`. A quantum deformation of `V` is an
action of the quantum group `U_q(𝔤)` on the same space, extended to a field `K` containing `q`.

The weight operators of the deformation are the operators on `K ⊗ V` through which one works with
it: the projections onto the weight spaces, which split the space, and the operators by which the
generators `K_i`, `E_i` and `F_i` of the quantum group act.

## Main definitions

* `QuantumGroup.weightProjection`: the projection of a weight module onto one of its weight
  spaces, along the sum of the others.
* `QuantumGroup.IsQuantumDeformation.weightOperators`: the weight operators of a quantum
  deformation, as a quadruple of families of operators.
-/

namespace QuantumGroup

open TensorProduct

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  {K : Type*} [Field K] [Algebra ℂ K]

/-- The projection of a module `V` that is the sum of its weight spaces onto the weight space
`V_μ`, along the sum of the weight spaces of the other weights: it fixes the vectors of weight
`μ` and kills the vectors of every other weight. -/
noncomputable def weightProjection
    (hV : ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule = ⊤)
    (μ : Module.Dual ℂ H) : Module.End ℂ V :=
  Submodule.projection _ _ (b.isCompl_lieWeightSpace V hV μ)

variable {b V}

/-- The weight operators of a quantum deformation `ρ` of a module `V` of finite dimension over the
semisimple complex Lie algebra `𝔤`, where `V` is a weight module: the sum of its weight spaces
`V_μ`, `μ` a linear form on the Cartan subalgebra `𝔥`. They are four families of operators on the
space `K ⊗ V` of the deformation, in this order.

* The projections: for every linear form `μ` on `𝔥`, the projection onto the weight space `V_μ`,
  extended to `K`, along the sum of the other weight spaces. These projections split the space
  into the weight spaces of `V`.
* The operators `K_i`: the action of the generator `K_i` of the quantum group. On `V_μ`, for an
  integral weight `μ`, it is multiplication by `q_i ^ μ(h i)`, where `q_i = q ^ (d i)`.
* The operators `E_i`, then the operators `F_i`: the actions of the generators `E_i` and `F_i`.
  The first maps `V_μ` into `V_(μ + α_i)` and the second maps it into `V_(μ - α_i)`, for the
  simple root `α_i`.

See more: standard textbooks
Convention: a weight module is a module that is the sum of its weight spaces for the Cartan subalgebra, the hypothesis `hV`; the weights are all linear forms on `𝔥`, and those with a nonzero weight space are integral. The operators act on `K ⊗ V`, the space of the deformation, and `V_μ` stands there for its extension `Submodule.baseChange` to `K`. The generator `K_i` is `K (root i)` of the root lattice datum, as in `QuantumGroup.IsQuantumDeformation`; the operators of the inverses `K_i⁻¹` are the inverses of the operators `K_i` and are not listed. The data are returned as a quadruple: projections, `K`, `E`, `F`. -/
@[nolint unusedArguments]
noncomputable def IsQuantumDeformation.weightOperators [FiniteDimensional ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] [FiniteDimensional ℂ V] {C : CartanDatum ι}
    {hC : ∀ i j, C.cartan i j = b.A j i} {q : Kˣ} {hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1}
    {ρ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Module.End K (K ⊗[ℂ] V)}
    (_h : IsQuantumDeformation b V C hC q hq ρ)
    (hV : ⨆ μ : Module.Dual ℂ H, (LieModule.weightSpace V μ).toSubmodule = ⊤) :
    (Module.Dual ℂ H → Module.End K (K ⊗[ℂ] V)) × (ι → Module.End K (K ⊗[ℂ] V)) ×
      (ι → Module.End K (K ⊗[ℂ] V)) × (ι → Module.End K (K ⊗[ℂ] V)) :=
  (fun μ => (weightProjection b V hV μ).baseChange K,
    fun i => ρ (Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)),
    fun i => ρ (Uq.E K q (RootDatum.rootLattice C) i),
    fun i => ρ (Uq.F K q (RootDatum.rootLattice C) i))

end QuantumGroup
