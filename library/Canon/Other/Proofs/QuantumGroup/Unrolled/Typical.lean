import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.HighestWeight

/-!
# Typical modules of the unrolled quantum group of `sl₂`

For a complex number `α` the module `V_α` has dimension `r` and highest weight `α + r - 1`; it is
simple when `α` lies in `(ℂ ∖ ℤ) ∪ rℤ`, the typical values of the sources, and there its modified
dimension is non-zero. The one-dimensional modules with weights in `rℤ` are also defined.

## Main definitions

* `Canon.UnrolledWeightModule.typicalParameters`, `Canon.UnrolledWeightModule.highestWeightModule`
* `Canon.UnrolledWeightModule.modifiedDim`
* `Canon.UnrolledWeightModule.lineModule`
-/

noncomputable section

open CategoryTheory

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable (r : ℕ) [r.AtLeastTwo]

omit [r.AtLeastTwo] in
/-- The parameters of the typical modules: `(ℂ ∖ ℤ) ∪ rℤ`.

-/
def typicalParameters : Set ℂ :=
  {α | (∀ n : ℤ, α ≠ n) ∨ ∃ k : ℤ, α = k * r}

/-- The module `V_α` of highest weight `α + r - 1`: it has a basis `v₀, …, v_(r-1)` with `v_i` of
weight `α + r - 1 - 2 i`, `F v_i = v_(i+1)` and `E v_i = [i] [α + r - i] v_(i-1)`, where
`[x] = {x} / {1}`.


-/
def highestWeightModule (α : ℂ) : UnrolledWeightModule r :=
  ⟨⟨FGModuleCat.of ℂ (Fin r → ℂ),
      lift (hwE r α) (hwF r) (hwDiag r fun i => hwWeight r α i)
        (hwDiag r fun i => qPow r (hwWeight r α i))
        (hwDiag r fun i => qPow r (-hwWeight r α i)) (hw_rel r α)⟩,
    isWeightModule_of_single (fun i => hwWeight r α i)
      (fun i => by simp [hwDiag_single]) fun i => by simp [hwDiag_single]⟩

omit [r.AtLeastTwo] in
/-- The modified dimension `d(α) = (-1)^(r-1) ∏ {j} / {α + r - j}` over `j = 1, …, r - 1`, equal to
`(-1)^(r-1) r {α} / {r α}` when `r ≥ 2` and `α` is not an integer.


-/
def modifiedDim (α : ℂ) : ℂ :=
  (-1) ^ (r - 1) * ∏ j ∈ Finset.range (r - 1),
    qBracket r (j + 1 : ℕ) / qBracket r (α + r - (j + 1 : ℕ))

/-- The one-dimensional module `ℂ^H_(kr)`: `E` and `F` act by zero and `H` by `k r`.

-/
def lineModule (k : ℤ) : UnrolledWeightModule r :=
  ⟨⟨FGModuleCat.of ℂ ℂ, (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (lineCharacter r k)⟩,
    isWeightModule_line k⟩

end Canon.UnrolledWeightModule
