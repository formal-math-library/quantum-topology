import Canon.Other.Proofs.QuantumGroup.Unrolled.RMatrix

/-!
# The twist operator of the unrolled quantum group of `sl₂`

Ohtsuki's operator `θ = K^(r-1) ∑ {1}^(2n) / {n}! q^(n (n - 1) / 2) S(Fⁿ) q^(-H² / 2) Eⁿ` acts on
every weight module; its inverse is the twist of the category of weight modules.
-/

noncomputable section

namespace Canon.UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The operator `q^(-H² / 2)`: multiplication by `q ^ (-μ² / 2)` on the weight space of `μ`. -/
def qPowNegHalfSq (X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)) : Module.End ℂ X :=
  eigenMap (X.action H) fun μ => qPow r (-(μ ^ 2 / 2))

/-- Ohtsuki's operator
`K^(r-1) ∑ {1}^(2n) / {n}! q^(n (n - 1) / 2) S(Fⁿ) q^(-H² / 2) Eⁿ` over `n < r`.


-/
def twistOperator (X : FinDimModule ℂ (UnrolledQuantumGroup r)) : Module.End ℂ X :=
  X.action (K ^ (r - 1)) * ∑ n ∈ Finset.range r, rMatrixCoeff r n •
    (X.action (HopfAlgebra.antipode ℂ (F ^ n : UnrolledQuantumGroup.Carrier r)) * qPowNegHalfSq X *
      X.action (E ^ n))

lemma qPowNegHalfSq_apply {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)} {μ : ℂ} {x : X}
    (hx : x ∈ weightSpace X μ) : qPowNegHalfSq X x = qPow r (-(μ ^ 2 / 2)) • x :=
  eigenMap_apply (mem_weightSpace.1 hx) _

end Canon.UnrolledQuantumGroup
