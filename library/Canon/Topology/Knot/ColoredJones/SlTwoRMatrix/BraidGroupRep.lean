/-
The braid group representations built from the R-matrices of `sl₂`.
-/
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.Lift
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.GeneratorBraidRelation

/-!
# The action of the braid group on the tensor products of the `V(n)`

The braiding operators satisfy the braid relations, so the operators of words in the generators
depend on the braid alone.

## Main definitions

* `QuantumSlTwo.braidGroupRep m`: the action of `B_m` on the direct sum of all `V(n₁) ⊗ ⋯ ⊗ V(n_m)`.
* `QuantumSlTwo.braidRep β c`: the operator `τ(β)(c₁, …, c_m)`.
-/

noncomputable section

namespace QuantumSlTwo

open SlTwoBraidRep

/-- The action of the braid group on `m` strands on the direct sum, over all the tuples
`(n₁, …, n_m)`, of the spaces `V(n₁) ⊗ ⋯ ⊗ V(n_m)`: a generator acts by its braiding operator. -/
def braidGroupRep (m : ℕ) :
    BraidGroup m →* (ColoredTensor m ≃ₗ[RatFunc ℚ] ColoredTensor m) :=
  PresentedGroup.toGroup (ColoredBraidLift.gen_relators BraidRelation.generatorBraidRel m)

/-- The operator `τ(β)` of a braid `β` on `m` strands at the tuple `c = (n₁, …, n_m)`, from
`V(n₁) ⊗ ⋯ ⊗ V(n_m)` to the tensor product of the same factors in the order of the lower ends of
the strands of `β`.  A generator `σ_i^{±1}` acts by `B_±(n_i, n_{i+1})` on the factors `i`,
`i + 1`, and a product `β'β''` by the composite `τ(β') τ(β'')`; thus, for a word in the
generators, the operators are applied from the last letter to the first, and the result depends
only on the braid.

See more: garoufalidis-le-q-holonomic p.11
See more: garoufalidis-le-q-holonomic p.12
Convention: the target tuple is `j ↦ c (π⁻¹ j)`, with `π` the image of `β` under `BraidGroup.toPerm`, so `σ_i` exchanges `n_i` and `n_{i+1}` and the permutation `β̄` of the source is `π⁻¹`; the field is `ℚ(X)`, the generators are numbered from `0`, and `V(n)` has the basis indexed by `0, …, n - 1`. -/
def braidRep {m : ℕ} (β : BraidGroup m) (c : Fin m → ℕ) :
    TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ]
      TensorRep (RatFunc ℚ) (c ∘ ⇑(BraidGroup.toPerm m β)⁻¹) :=
  DirectSum.component (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c) _ ∘ₗ
    (braidGroupRep m β).toLinearMap ∘ₗ
      DirectSum.lof (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c) c

end QuantumSlTwo
