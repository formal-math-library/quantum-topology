/-
The braiding of a matrix module of a quantum group, by the product formula for the R-matrix.
-/
import Canon.QuantumInvariant.Braiding
import Canon.QuantumGroup.DividedPower
import Canon.QuantumGroup.WeightBraiding
import Canon.RootSystem.ReducedWord
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.MatrixAlgebra

/-!
# The braiding of a module, written out

Let `C` be a Cartan datum on a finite index type `I`, `K` a field and `s` a unit of `K`; as in
`Canon.QuantumInvariant.Braiding` the quantum group is `Uq K (s ^ D) (RootDatum.rootLattice C)`,
with `D` the determinant of the Cartan matrix, and a module with a basis indexed by `ι` is an
algebra map `ρ` to the matrices `Matrix ι ι K`.

The universal R-matrix acts on the tensor product of two such modules through the product formula
along a word `w` in the index set, `QuantumGroup.rMatrixFormula`, fed with the divided powers of the
generators, the projections onto the weight spaces and the values of the diagonal part on pairs
of weights.  Composing with the exchange of the two factors gives the braiding.

## Main definitions

* `QuantumGroup.weightProj C s ρ μ`: the projection of the module `ρ` onto its weight space of
  weight `μ`.
* `QuantumGroup.braiding C s ρ ρ' w`: the braiding `V ⊗ W → W ⊗ V` of the modules `V` and `W`
  given by `ρ` and `ρ'`, written along a reduced word `w` of the longest element of the Weyl
  group.
-/

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The weight space of weight `μ` of the module `ρ`: the vectors `x` with
`K_i x = v ^ (d i * μ i) • x` for all `i`, where `v = s ^ D`. -/
def weightVectors (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (μ : I → ℤ) : Submodule K (ι → K) where
  carrier := {x | IsWeightVector C s ρ μ x}
  add_mem' := fun {x y} hx hy i => by rw [Matrix.mulVec_add, hx i, hy i, smul_add]
  zero_mem' := fun i => by rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' := fun a x hx i => by rw [Matrix.mulVec_smul, hx i, smul_comm]

open Classical in
/-- The projection of the module `ρ` onto its weight space of weight `μ`, along the sum of the
weight spaces of the other weights, as a matrix.  It is the zero matrix when the weight space of
`μ` and the sum of the others are not complementary; they are complementary for every `μ` when
the module is the direct sum of its weight spaces. -/
noncomputable def weightProj
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (μ : I → ℤ) :
    Matrix ι ι K :=
  if h : IsCompl (weightVectors C s ρ μ) (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) then
    LinearMap.toMatrix' ((weightVectors C s ρ μ).projection
      (⨆ ν : {ν : I → ℤ // ν ≠ μ}, weightVectors C s ρ ν) h)
  else 0

open Classical in
/-- The braiding `V ⊗ W → W ⊗ V` of two modules of the quantum group, `V` given by `ρ` and `W` by
`ρ'`, along a reduced word `w` of the longest element: the map `x ⊗ y ↦ P (y ⊗ x)`, where `P` is
the product formula `QuantumGroup.rMatrixFormula` along `w`, acting on `W ⊗ V` and fed with

* the parameters `v i = v ^ d i`, where `v = s ^ D`;
* the divided powers `E_i^(t)`, `F_i^(t)` of the generators at `v i`, in `W` for the first leg
  and in `V` for the second;
* the projections `weightProj` onto the weight spaces of `W` and of `V`;
* the diagonal part, which multiplies the tensor of vectors of weights `μ` and `ν` by
  `v ^ (μ, ν) = s ^ (D * (μ, ν))`.

For `v` not a root of unity and modules that are sums of weight spaces, this is the braiding
`ψ_{V,W}`, `x ⊗ y ↦ ∑ β y ⊗ α x`, for the universal R-matrix `R = ∑ α ⊗ β = D Θ⁻¹` of Habiro and
Lê, whose coproduct is `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`: `R` is `P`
with its legs exchanged.  The value is zero for any other word and for a module that is not such
a sum.  It is zero as well if some `v i` is a root of unity, for all modules: a weight space then
belongs to several weights and the projections are zero.  A sum with infinitely many non-zero
terms counts as zero.

See more: habiro-bottom-tangles p.48
See more: habiro-le-unified-simple-lie p.42
See more: habiro-le-unified-simple-lie p.43
Convention: `R = D Θ⁻¹` of Habiro and Lê at `v = s ^ D` in a field, their longest reduced sequence being the argument `w`; `Θ⁻¹ = ∏_{γ_1, …, γ_t} ∑ v_γ^(n(n-1)/2) (v_γ - v_γ⁻¹)^n F_γ^(n) ⊗ E_γ^n`; zero for another word, a root of unity `v_i`, a module not the sum of its weight spaces, infinite sums. -/
noncomputable def braiding (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K)
    (w : List I) : Matrix (ι' × ι) (ι × ι') K :=
  if C.IsLongestWord w then
    (Matrix.kroneckerAlgEquiv ι' ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i)
        (fun i t => ρ' (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (fun i t => ρ' (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (weightProj C s ρ')
        (fun i t => ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (fun i t => ρ (dividedPowerB ((s ^ C.index) ^ C.d i)
          (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t))
        (weightProj C s ρ) w)).submatrix id Prod.swap
  else 0

end QuantumGroup
