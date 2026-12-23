import Canon.Comodule.Basic
import Canon.Published2.QuantumMatrix.SlPairing

/-!
# The primitive vectors of a comodule of `O_q(SL_n)`

A comodule of `O_q(SL_n)` is a module of `U_q(sl_n)`.  Its highest weight vectors are found among
the vectors that the raising operators kill.

## Main definition

* `Published2.OqSL.primitiveVectors hq M`: the subspace of the vectors that all `E i` kill.
-/

universe u w

open QuantumGroup

namespace Published2.OqSL

/-- The subspace of the **primitive vectors** of a comodule `M` of `O_q(SL_n)`: the vectors `m` with
`E i • m = 0` for all generators `E i` of `U_q(sl_n)`, which acts on `M` by `u • m = ∑ ⟨u, m₁⟩ m₀`.
Here `∑ m₀ ⊗ m₁` is the coaction of `m`, and `⟨u, a⟩` is the pairing of `U_q(sl_n)` with
`O_q(SL_n)`.  The highest weight vectors are the nonzero weight vectors in this subspace.

See more: standard textbooks -/
noncomputable def primitiveVectors {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)
    (M : Comod.{u, u, w} k (OqSL k q n).1) : Submodule k M :=
  ⨅ i, LinearMap.ker ((TensorProduct.rid k M).toLinearMap ∘ₗ
    (LinearMap.applyₗ (Uq.E k q _ i) ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
      (QuantumMatrix.slPairing q n hq).toLinearMap).lTensor M ∘ₗ M.coact)

end Published2.OqSL
