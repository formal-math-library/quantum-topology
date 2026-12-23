/-
The universal R-matrix of the group algebra of a finite cyclic group.
-/
import Canon.Lemmas.HandleCalculus.Triplets.CyclicRMatrix

/-!
# The R-matrix of a finite cyclic group

`Published3.cyclicRMatrix ψ` is the universal R-matrix `N⁻¹ ∑ ψ(a b) [a] ⊗ [b]` of the group algebra
of `ℤ/N` that comes from a character `ψ` of `ℤ/N`.
-/

namespace Published3

open TensorProduct

variable {k : Type*} [Field k] {N : ℕ} [NeZero N]

/-- The R-matrix `N⁻¹ ∑ ψ(a b) [a] ⊗ [b]` of the group algebra of the cyclic group `ℤ/N`, the sum
running over the elements `a` and `b` of `ℤ/N`, for a character `ψ` of `ℤ/N` with values in the
field `k`.  For `k = ℂ` and `ψ a = exp (2πi a / N)` it is that of the source.

See more: ccc-4-manifold-invariants p.57
Convention: any field k and any character ψ; the R-matrix is universal if ψ is primitive and N is not zero in k. -/
noncomputable def cyclicRMatrix (ψ : AddChar (ZMod N) k) :
    MonoidAlgebra k (Multiplicative (ZMod N)) ⊗[k] MonoidAlgebra k (Multiplicative (ZMod N)) :=
  HandleCalculus.cyclicRMatrix ψ

end Published3
