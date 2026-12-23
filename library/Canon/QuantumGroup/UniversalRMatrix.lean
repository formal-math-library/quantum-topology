/-
The universal R-matrix of a quantum group in the completion over `O_int`.
-/
import Canon.QuantumGroup.IntegrableRep
import Canon.QuantumGroup.QuasiRFamily
import Canon.QuantumInvariant.WeightForm
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The universal R-matrix in `𝒰⁽²⁾`

Let `q = s ^ D`, `D` the determinant of the Cartan matrix, so that `q ^ (λ, μ)` is a power of `s`
for all weights `λ`, `μ`.  The universal R-matrix is `R^U = Θ κ⁻¹`, with `Θ` the quasi-R-matrix
in `U⁻ ⊗ U⁺` and `κ` the operator `q ^ (λ, μ)` on vectors of weights `λ`, `μ`; it satisfies
`Δ(u) R^U = R^U Δᵒᵖ(u)`, `(Δ ⊗ id) R^U = R₂₃ R₁₃` and `(id ⊗ Δ) R^U = R₁₂ R₁₃`.

## Main definitions

* `QuantumGroup.OIntRep.IsUniversalRMatrix`: a universal R-matrix of `U` in `𝒰⁽²⁾`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- `Δ(u) R = R Δᵒᵖ(u)` for every `u` in `U`: on `M ⊗ N`, `Δ(u)` is the action of `u` on the
tensor product in `O_int` and `Δᵒᵖ(u)` is the action on `N ⊗ M` carried over by the exchange of
the factors. -/
def Intertwines (R : completionTwo C (s ^ C.index)) : Prop :=
  ∀ (M N : OIntRep C (s ^ C.index)) (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)),
    tensorRho M.ρ N.ρ u ∘ₗ R.1 M N =
      R.1 M N ∘ₗ (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ tensorRho N.ρ M.ρ u ∘ₗ
        (TensorProduct.comm k M.V N.V).toLinearMap

/-- `(Δ ⊗ id) R = R₂₃ R₁₃` and `(id ⊗ Δ) R = R₁₂ R₁₃` on `(M ⊗ N) ⊗ P`, for all objects, with
the associators inserted. -/
def LegRelations (R : completionTwo C (s ^ C.index)) : Prop :=
  ∀ M N P : OIntRep C (s ^ C.index),
    let R₁₂ : Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V) := (R.1 M N).rTensor P.V
    let R₁₃ : Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V) :=
      (TensorProduct.rightComm k M.V P.V N.V).toLinearMap ∘ₗ (R.1 M P).rTensor N.V ∘ₗ
        (TensorProduct.rightComm k M.V N.V P.V).toLinearMap
    let R₂₃ : Module.End k ((M.V ⊗[k] N.V) ⊗[k] P.V) :=
      (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap ∘ₗ (R.1 N P).lTensor M.V ∘ₗ
        (TensorProduct.assoc k M.V N.V P.V).toLinearMap
    R.1 (M.tensor N) P = R₂₃ ∘ₗ R₁₃ ∧
      (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap ∘ₗ R.1 M (N.tensor P) ∘ₗ
        (TensorProduct.assoc k M.V N.V P.V).toLinearMap = R₁₂ ∘ₗ R₁₃

/-- `R = Θ κ⁻¹`: for the quasi-R-matrix `Θ = ∑ Θ_ν` of `U`, in `U⁻ ⊗ U⁺`, only finitely many
`Θ_ν` do not kill `v ⊗ w`, for vectors of weights `x` and `y`, and there `R` is
`q ^ (-(x, y)) ∑ Θ_ν`. -/
def HasStandardForm (R : completionTwo C (s ^ C.index)) : Prop :=
  ∃ θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C),
    Uq.IsQuasiRMatrix k (s ^ C.index) C θ ∧
    (∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
      ∀ w ∈ N.weightPiece y,
      {ν | Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map M.ρ N.ρ (θ ν)) (v ⊗ₜ[k] w) ≠ 0}.Finite ∧
        R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
          ∑ᶠ ν, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Algebra.TensorProduct.map M.ρ N.ρ (θ ν)) (v ⊗ₜ[k] w))

/-- An element `R` of `𝒰⁽²⁾` is a **universal R-matrix** `R^U` of `U = U_q(𝔤)`, `q = s ^ D`:

* it is invertible, `Δ(u) R = R Δᵒᵖ(u)` for every `u` in `U`, and
  `(Δ ⊗ id) R = R₂₃ R₁₃`, `(id ⊗ Δ) R = R₁₂ R₁₃`: the defining properties;
* it is `Θ κ⁻¹`, with `Θ` the quasi-R-matrix of `U` and `κ` acting on vectors of weights `x`,
  `y` as `q ^ (x, y)`: the normalisation, by which it is unique.

See more: balagovic-kolb-universal-k-matrix p.4
See more: balagovic-kolb-universal-k-matrix p.17
See more: balagovic-kolb-universal-k-matrix p.18
Convention: the two defining properties of p.4, invertibility as on p.21, and the form `R κ⁻¹` of p.17 with `R` the quasi-R-matrix, which fixes it; `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` is that of `tensor`; `q ^ (x, y)` is `s ^ (D (x, y))`. -/
def IsUniversalRMatrix (R : completionTwo C (s ^ C.index)) : Prop :=
  IsUnit R ∧ Intertwines R ∧ LegRelations R ∧ HasStandardForm R

end QuantumGroup.OIntRep
