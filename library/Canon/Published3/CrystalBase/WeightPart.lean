/-
The weight spaces of the negative part of a quantum group.
-/
import Mathlib.Data.Finsupp.SMul
import Canon.QuantumGroup.LusztigAlgebra

/-!
# The weight spaces of the negative part

Lusztig's algebra `f` is graded by `ℕ[I]`.  Given simple roots `α_i` in an abelian group `P`, for
instance the weight lattice of a Lie algebra, the degree `ν` becomes the weight `-∑ i, ν_i α_i`, and
the negative part of the quantum group gets weight spaces at all elements of `P`.

## Main definitions

* `Published3.CrystalBase.negWeightPart C α μ`: the weight space `U_q^-(𝔤)_μ`, for `μ` in `P`.
-/

noncomputable section

namespace Published3.CrystalBase

open QuantumGroup

/-- **The weight space `U_q^-(𝔤)_μ` of the negative part** of a quantum group, for an element `μ` of
an abelian group `P` with simple roots `α_i`: the sum of the homogeneous parts `f_ν` of Lusztig's
algebra `f` whose degree `ν` satisfies `μ = -∑ i, ν_i α_i`.

See more: kashiwara-saito-geometric-crystal p.5
Convention: the negative part is Lusztig's algebra `f`, which has no torus, so the grading of `f` stands for the source's condition `q^h x q^(-h) = q^⟨h, μ⟩ x`; for a weight lattice the two agree. -/
def negWeightPart {I : Type*} (C : CartanDatum I) {P : Type*} [AddCommGroup P] (α : I → P) (μ : P) :
    Submodule (RatFunc ℚ) (LusztigAlgebraB C) :=
  ⨆ (ν : I →₀ ℕ) (_ : μ = -ν.sum fun i n => n • α i), LusztigAlgebraB.weightSpace C ν

end Published3.CrystalBase

end
