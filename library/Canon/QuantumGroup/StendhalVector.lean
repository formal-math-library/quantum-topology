/-
The vector of a Stendhal triple with signed black strands.
-/
import Canon.QuantumGroup.StandardVector

/-!
# The vector `p^i_κ` of a Stendhal triple with signed labels

Let `C` be a Cartan datum on `I`, let `W` be a weight lattice for it and let
`lam = (λ₁, …, λ_ℓ)` be a list of dominant weights.  A Stendhal triple `(i, λ, κ)` with signed
labels has `ℓ` red strands, which stand for the factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, and `n` black
strands, the `a`-th of which carries a signed label `i a = ±j` with `j` in `I`; the weakly
increasing map `κ` sends a red strand to the number of black strands on its left.  The triple
determines a vector `p^i_κ` of the tensor product by recursion on the rightmost strand: a red
strand tensors the vector of the other strands with the highest weight vector of the last
factor, a black strand with label `+j` applies `E_j` and one with label `-j` applies `F_j` to
the vector of the other strands.

## Main definitions

* `QuantumGroup.IntegrableModule.stendhalVector W lam hlam i κ`: the vector `p^i_κ`, for the
  signed labels `i a = (±1, j)` of the black strands read from the left.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l n : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The vector `p^i_κ` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` attached to a Stendhal triple `(i, λ, κ)` with
signed labels, for dominant weights `λ_m = lam m` of a weight lattice `W`.  The black strands
are read from the left; the black strand `a` carries the signed label `i a = (ε, j)`, which
stands for `+j` if `ε = 1` and for `-j` if `ε = -1`, and `κ m` is the number of black strands
on the left of the red strand `m`.  Starting from the tensor product `v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}` of
the highest weight vectors, one applies for each black strand `a` in turn, from the leftmost to
the rightmost, the generator `E_j` if its label is `+j` and the generator `F_j` if its label is
`-j`; the generator acts through the coproduct on the factors of the red strands on the left of
the black strand `a`, those with `κ m ≤ a`, and by the identity on the other factors.

So without strands the vector is `1`; a rightmost red strand tensors the vector of the other
strands with `v_{λ_ℓ}`; a rightmost black strand with label `+j`, respectively `-j`, applies
`E_j`, respectively `F_j`, to the vector of the other strands.

See more: webster-knot-invariants-higher-rep p.45
See more: webster-knot-invariants-higher-rep p.45
Convention: a label `±j` is the pair `(±1, j)`; strands are counted from 0 and `κ m` is the number of black strands left of the red strand `m`, the source's `κ(m)`; the recursion on the rightmost strand is unfolded from the left; `Δ E_j = E_j ⊗ 1 + K_j ⊗ E_j`, `Δ F_j = F_j ⊗ K_j⁻¹ + 1 ⊗ F_j`, as in the source. -/
noncomputable def stendhalVector (i : Fin n → ℤˣ × I) (κ : Fin l →o Fin (n + 1)) :
    ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m) :=
  Fin.foldl n
    (fun x a => (if (i a).1 = 1 then RootForm.raiseGen C (fun m => labels W (lam m))
        else RootForm.lowerGen C (fun m => labels W (lam m)))
      (Finset.card {m : Fin l | (κ m).val ≤ a.val}) (i a).2 x)
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m))

end IntegrableModule

end QuantumGroup
