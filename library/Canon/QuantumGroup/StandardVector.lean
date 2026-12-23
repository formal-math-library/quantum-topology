/-
The standard vectors of a tensor product of integrable highest weight modules.
-/
import Canon.Lemmas.QuantumGroup.TensorRaise
import Canon.KLR.TensorProductAlgebra
import Canon.QuantumGroup.IntegrableModule

/-!
# Standard vectors in tensor products of integrable highest weight modules

Let `C` be a Cartan datum on `I` and let `lam = (λ₁, …, λ_ℓ)` be a list of dominant integral
weights.  A double Stendhal triple `(i, κ)` records an arrangement of `ℓ` red strands, which
stand for the factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, and of black strands with labels `i₁, …, i_n` in
`I`, each oriented downwards or upwards; in a Stendhal triple all black strands are oriented
downwards.  It determines a vector `p^i_κ` of the tensor product: reading the strands from the
left, a red strand adds the highest weight vector of its factor on the right, and a black strand
with label `j` applies to the tensor product of the factors read so far the operator `F_j` if
it is oriented downwards and the operator `E_j` if it is oriented upwards.  The operators act on
the tensor product through the coproduct, or, if one asks for it, through its bar-conjugate, in
which `q` and the `K_j` are inverted.

## Main definitions

* `QuantumGroup.IntegrableModule.standardVector W lam hlam s up bar`: the vector `p^i_κ` of the
  double Stendhal triple given by the Stendhal triple `s = (i, κ)` and the orientations `up` of
  its black strands, for dominant weights `lam m` of a weight lattice `W`;
  `standardVector W lam hlam s` is the vector of the Stendhal triple `s`, and
  `standardVector W lam hlam s (bar := true)` the one formed with the bar-conjugate coproduct.
* `QuantumGroup.IntegrableModule.Carrier.standardVector C n s up bar`: the same vector in the tensor
  product of the spaces with `⟨h_i, λ_m⟩ = n m i`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The generator `F_i` on the first `r` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, through the
bar-conjugate coproduct `F_i ⊗ K_i + 1 ⊗ F_i`: the sum over the factors `m < r` of the operators
that act by `F_i` on the factor `m`, by `K_i` on the other factors `m' < r` on its right, and by the
identity on all others. -/
noncomputable def lowerGenBar (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  ∑ m : Fin l with m.val < r, PiTensorProduct.map fun m' =>
    if m' < m then 1 else if m' = m then opF C (lam m') i
    else if m'.val < r then opK C (lam m') i else 1

/-- The generator `E_i` on the first `r` factors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, through the
bar-conjugate coproduct `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`: the sum over the factors `m < r` of the operators
that act by `E_i` on the factor `m`, by `K_i⁻¹` on the factors on its left, and by the identity on
all others. -/
noncomputable def raiseGenBar (r : ℕ) (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, Carrier C (lam m)) :=
  ∑ m : Fin l with m.val < r, PiTensorProduct.map fun m' =>
    if m' < m then opKInv C (lam m') i else if m' = m then opE C (lam m') i else 1

end IntegrableModule.RootForm

namespace IntegrableModule.Carrier

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The standard vector of a double Stendhal triple in the tensor product of the spaces of the
integrable highest weight modules with `⟨h_i, λ_m⟩ = lam m i`: starting from the tensor product of
the highest weight vectors, one applies for each black strand `a` in turn, from the leftmost to
the rightmost, the operator `F_j` of its label `j = s.seq a`, or `E_j` if `up a` is true, acting
through the coproduct on the factors of the red strands on the left of that black strand; if `bar`
is true, the operators act through the bar-conjugate coproduct. -/
noncomputable def standardVector {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (up : Fin (Multiset.card ν) → Bool := fun _ => false) (bar : Bool := false) :
    ⨂[RatFunc ℚ] m, Carrier C (lam m) :=
  Fin.foldl (Multiset.card ν)
    (fun x a =>
      (match bar with
        | false => if up a then RootForm.raiseGen C lam else RootForm.lowerGen C lam
        | true => if up a then RootForm.raiseGenBar C lam else RootForm.lowerGenBar C lam)
      (Finset.card {m : Fin l | (s.kappa m).val ≤ a.val}) (s.seq a) x)
    (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m))

end IntegrableModule.Carrier

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The standard vector `p^i_κ` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` attached to a double Stendhal triple, for
dominant weights `λ_m = lam m` of a weight lattice `W`:
the Stendhal triple `s = (i, κ)` gives the labels `i₁, …, i_n` of the black strands from the
left and their places among the red strands, and the black strand `a` is oriented upwards if
`up a` is true and downwards otherwise.  Starting from the tensor product
`v_{λ₁} ⊗ ⋯ ⊗ v_{λ_ℓ}` of the highest weight vectors, one applies for each black strand in turn,
from the leftmost to the rightmost, the operator `F_j` of its label `j` if the strand is oriented
downwards and the operator `E_j` if it is oriented upwards, acting through the coproduct on the
tensor product of the factors of the red strands on the left of that black strand and by the
identity on the factors of the red strands on its right.  Without the argument `up` all black
strands are oriented downwards: `standardVector W lam hlam s` is the vector of the Stendhal
triple `s`.  The coproduct is `Δ E_j = E_j ⊗ 1 + K_j ⊗ E_j`, `Δ F_j = F_j ⊗ K_j⁻¹ + 1 ⊗ F_j`; if the
argument `bar` is true, it is its bar-conjugate, with `K_j` and `K_j⁻¹` exchanged.

See more: webster-knot-invariants-higher-rep p.45
Convention: `E_j`, `F_j` act by the source's coproduct, or with `bar := true` by its bar-conjugate (p.44); a double Stendhal triple is the triple `s` with the orientations `up` of its black strands, for the labels `+j` (upwards, `E_j`) and `-j` (downwards, `F_j`), all downwards by default; the source's recursion on the rightmost strand is unfolded. -/
noncomputable def standardVector {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (up : Fin (Multiset.card ν) → Bool := fun _ => false) (bar : Bool := false) :
    ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m) :=
  Carrier.standardVector C (fun m => labels W (lam m)) s up bar

end IntegrableModule

end QuantumGroup
