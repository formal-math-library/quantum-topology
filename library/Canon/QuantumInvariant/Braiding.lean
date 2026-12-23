/-
Weight vectors and the braiding of a module of a quantum group in matrix form.
-/
import Canon.QuantumInvariant.WeightForm
import Canon.QuantumGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Mul

/-!
# Weight vectors, singular vectors and the braiding of a module in matrix form

Let `C` be a Cartan datum on a finite index type `I`, `K` a field and `s` a unit of `K`, thought
of as `v ^ (1 / D)`, where `D` is the determinant of the Cartan matrix.  The quantum group is
`Uq K (s ^ D) (RootDatum.rootLattice C)`: its parameter is `v = s ^ D` and its torus is generated
by the `K_i = K (single i 1)`.

A module of finite dimension with a chosen basis is an algebra map `ρ` from the quantum group to
the matrices `Matrix ι ι K`; vectors are functions `ι → K`.  Weights are integer vectors
`μ : I → ℤ`, the coordinates in the fundamental weights.

## Main definitions

* `QuantumGroup.IsWeightVector C s ρ μ x`, `QuantumGroup.IsSingular C s ρ x`: the vector `x` has
  weight `μ`; it is killed by every `E_i`.
* `QuantumGroup.IsBraiding C s ρ c`: the matrix `c` has the two properties that characterise
  the braiding of the module `ρ` with itself.
-/

open scoped Kronecker

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable (μ : I → ℤ) (x : ι → K)

/-- The vector `x` has weight `μ` in the module `ρ`: each `K_i` multiplies it by
`v ^ (d i * μ i)`, where `v = s ^ D`.  The zero vector has every weight. -/
def IsWeightVector : Prop :=
  ∀ i, (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))).mulVec x =
    (((s ^ C.index) ^ ((C.d i : ℤ) * μ i) : Kˣ) : K) • x

/-- The vector `x` is singular in the module `ρ`: every `E_i` kills it. -/
def IsSingular : Prop :=
  ∀ i, (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec x = 0

/-- The matrix of `E_i` on the tensor square of the module `ρ`, for the coproduct
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
noncomputable def tensorE (i : I) : Matrix (ι × ι) (ι × ι) K :=
  ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ (1 : Matrix ι ι K) +
    ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₖ
      ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)

/-- The matrix of `F_i` on the tensor square of the module `ρ`, for the coproduct
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
noncomputable def tensorF (i : I) : Matrix (ι × ι) (ι × ι) K :=
  ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₖ
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
    (1 : Matrix ι ι K) ⊗ₖ ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)

/-- The matrix of `K_μ` on the tensor square of the module `ρ`, for the coproduct
`Δ K_μ = K_μ ⊗ K_μ`. -/
noncomputable def tensorK (γ : I →₀ ℤ) : Matrix (ι × ι) (ι × ι) K :=
  ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) ⊗ₖ
    ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ)

/-- The matrix `c`, an endomorphism of the tensor square of the module `ρ`, has the two
properties that characterise the braiding of `ρ` with itself: it commutes with the action of the
quantum group on the tensor square given by the coproduct `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i`,
`Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ`, and it sends `x ⊗ y` to
`v ^ (μ, ν) • y ⊗ x` whenever `x` has weight `μ` and `y` is a singular vector of weight `ν`.
Here `v ^ (μ, ν)` is `s ^ (D * (μ, ν))`, and vectors of the tensor square are functions on pairs,
`(x ⊗ y) (a, b) = x a * y b`.

The braiding itself is written out in `Canon.QuantumInvariant.RMatrixBraiding`; this predicate
is the test that a matrix is that braiding.  On a sum of highest weight modules the two
properties determine `c`, because the vectors `x ⊗ y` with `y` singular generate the tensor
square. -/
def IsBraiding (c : Matrix (ι × ι) (ι × ι) K) : Prop :=
  (∀ i, c * tensorE C s ρ i = tensorE C s ρ i * c) ∧
    (∀ i, c * tensorF C s ρ i = tensorF C s ρ i * c) ∧
      (∀ γ, c * tensorK C s ρ γ = tensorK C s ρ γ * c) ∧
        ∀ (κ ν : I → ℤ) (z y : ι → K), IsWeightVector C s ρ κ z → IsWeightVector C s ρ ν y →
          IsSingular C s ρ y →
            c.mulVec (fun p => z p.1 * y p.2) =
              ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun p : ι × ι => y p.1 * z p.2

end QuantumGroup
