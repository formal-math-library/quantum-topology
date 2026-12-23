import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Canon.QuantumGroup.Basic

/-!
# Quantum deformations of a module of a semisimple Lie algebra

Let `𝔤` be a semisimple complex Lie algebra of finite dimension with Chevalley generators `h i`,
`e i`, `f i` (a `LieAlgebra.Basis` of Mathlib); the `h i` are the simple coroots and span the
Cartan subalgebra `𝔥`. Let `V` be a `𝔤`-module of finite dimension, `K` a field that contains the
complex numbers and `q` an element of `K` that is not a root of unity.

A quantum deformation of `V` is an action of the quantum group `U_q(𝔤)` on the same vector
space, extended to `K`, in which the weight spaces of `V` keep their weights: on the weight space
of a weight `μ` the generator `K_i` acts as multiplication by `q_i ^ μ(h i)`, where
`q_i = q ^ (d i)`. The vector space does not change with `q`; the action does.

## Main definitions

* `QuantumGroup.IsQuantumDeformation`: an action of `U_q(𝔤)` on `K ⊗ V` is a quantum deformation
  of `V`.
-/

namespace QuantumGroup

open TensorProduct

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  {K : Type*} [Field K] [Algebra ℂ K]

/-- An action `ρ` of the quantum group `U_q(𝔤)` on the vector space `K ⊗ V` is a quantum
deformation of the module `V` of finite dimension over the semisimple complex Lie algebra `𝔤`
of finite dimension, for `q` in the field `K` not a root of unity. Here `b` gives Chevalley
generators of `𝔤`, the simple coroots `h i` spanning the Cartan subalgebra `𝔥`, the Cartan datum
`C` has the Cartan matrix of `𝔤` with symmetrizers `d i`, and `U_q(𝔤)` is the quantum group of
the root lattice datum of `C`, with `K_i = K (root i)` and `q_i = q ^ (d i)`.

The condition is on the weight spaces: for every linear form `μ` on `𝔥` with integer values
`x i = μ (h i)` on the simple coroots, the generator `K_i` acts on the weight space `V_μ` of
`V`, extended to `K`, as multiplication by `q_i ^ (x i)`. So the module `K ⊗ V` of the quantum
group has the weights of `V`, and each `K_i` acts on it through powers of `q_i`. The action of
the `E_i` and `F_i` is restricted only by the relations of the quantum group.

See more: cdm-vassiliev-book p.51
See more: egno-tensor-categories p.121
Convention: `b` is Mathlib's `LieAlgebra.Basis`, `b.A i j = α_i (h j)`, and `C.cartan i j = α_j (h i)`, so that `K_i E_j K_i⁻¹ = q_i ^ (C.cartan i j) E_j` in `Uq`. The symmetrizers `d i` are those of `C`, which present `Uq`; they are not normalised. The weight space `V_μ` is Mathlib's `LieModule.weightSpace` for the Cartan subalgebra, and its extension to `K` is `Submodule.baseChange`. -/
def IsQuantumDeformation [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    [FiniteDimensional ℂ V] (C : CartanDatum ι) (_hC : ∀ i j, C.cartan i j = b.A j i) (q : Kˣ)
    (_hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Module.End K (K ⊗[ℂ] V)) : Prop :=
  ∀ (μ : Module.Dual ℂ H) (x : ι → ℤ), (∀ i, μ (b.h' i) = x i) →
    ∀ w ∈ (LieModule.weightSpace V μ).toSubmodule.baseChange K, ∀ i,
      ρ (Uq.K K q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) w =
        (((q ^ C.d i) ^ x i : Kˣ) : K) • w

end QuantumGroup
