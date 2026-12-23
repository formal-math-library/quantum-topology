import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Braided
import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule

/-!
# The R-matrix of the unrolled quantum group of `sl₂`

Ohtsuki's R-matrix `q^(H ⊗ H / 2) ∑ {1}^(2n) / {n}! q^(n (n - 1) / 2) Eⁿ ⊗ Fⁿ` is no element of the
tensor square of the algebra; it is an operator on the tensor product of two weight modules.
-/

noncomputable section

open scoped TensorProduct
open Canon.FinDimModule (pairAction)

namespace Canon.UnrolledQuantumGroup

variable (r : ℕ) [r.AtLeastTwo]

omit [r.AtLeastTwo] in
/-- The coefficient `{1}^(2n) / {n}! q^(n (n - 1) / 2)` of the R-matrix, with
`{n}! = {1} {2} ⋯ {n}`. -/
def rMatrixCoeff (n : ℕ) : ℂ :=
  qBracket r 1 ^ (2 * n) / (∏ j ∈ Finset.range n, qBracket r (j + 1 : ℕ)) *
    qPow r (n * (n - 1) / 2)

omit [r.AtLeastTwo] in
/-- The finite sum `∑ {1}^(2n) / {n}! q^(n (n - 1) / 2) Eⁿ ⊗ Fⁿ` over `n < r`. -/
def rMatrixSum : UnrolledQuantumGroup.Carrier r ⊗[ℂ] UnrolledQuantumGroup.Carrier r :=
  ∑ n ∈ Finset.range r, rMatrixCoeff r n •
    ((E ^ n : UnrolledQuantumGroup.Carrier r) ⊗ₜ[ℂ] (F ^ n : UnrolledQuantumGroup.Carrier r))

variable {r}

/-- The operator `q^(H ⊗ H / 2)`: multiplication by `q ^ (μ ν / 2)` on the product of the weight
spaces of `μ` and `ν`. -/
def qPowHH (X Y : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)) : Module.End ℂ (X ⊗[ℂ] Y) :=
  eigenMap (pairAction X Y (H ⊗ₜ[ℂ] H)) fun ν => qPow r (ν / 2)

/-- The action of the R-matrix on the tensor product of two modules:
`q^(H ⊗ H / 2) ∑ {1}^(2n) / {n}! q^(n (n - 1) / 2) Eⁿ ⊗ Fⁿ`.


-/
def rMatrixAction (X Y : FinDimModule ℂ (UnrolledQuantumGroup r)) : Module.End ℂ (X ⊗[ℂ] Y) :=
  qPowHH X Y * pairAction X Y (rMatrixSum r)

lemma qPowHH_tmul {X Y : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)} {μ ν : ℂ} {x : X} {y : Y}
    (hx : x ∈ weightSpace X μ) (hy : y ∈ weightSpace Y ν) :
    qPowHH X Y (x ⊗ₜ y) = qPow r (μ * ν / 2) • (x ⊗ₜ[ℂ] y) := by
  refine eigenMap_apply ?_ _
  simp [mem_weightSpace.1 hx, mem_weightSpace.1 hy, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_smul, mul_comm]

end Canon.UnrolledQuantumGroup
