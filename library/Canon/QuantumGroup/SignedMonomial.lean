/-
The monomial of a signed sequence in the idempotented quantum group.
-/
import Canon.QuantumGroup.IdempotentedAlgebra

/-!
# The elements `E_i 1_λ` of the idempotented quantum group

A signed sequence `i = (ε₁ i₁, …, εₘ iₘ)` over the index set `I` of a Cartan datum is a word in
the generators `E_{+i} = E_i` and `E_{-i} = F_i` of the quantum group.  For a root datum with
weights `X` and simple roots `α i = i_X`, the weight of the sequence is
`i_X = ε₁ α i₁ + ⋯ + εₘ α iₘ`, and for every weight `λ` the product
`E_i 1_λ = E_{ε₁ i₁} ⋯ E_{εₘ iₘ} 1_λ` is an element of the idempotented quantum group `U̇`, of
right weight `λ` and of left weight `λ + i_X`.

## Main definitions

* `QuantumGroup.Udot.signedMonomial C α h s lam`: the element `E_s 1_lam` of `U̇`.
-/

namespace QuantumGroup

namespace Udot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] [DecidableEq X]
  (α : I → X) (h : I → X →+ ℤ)

/-- The element `E_i 1_λ = E_{ε₁ i₁} E_{ε₂ i₂} ⋯ E_{εₘ iₘ} 1_λ` of the idempotented quantum
group `U̇` attached to a signed sequence `i = (ε₁ i₁, …, εₘ iₘ)` and a weight `λ`, where
`E_{+i} = E_i` and `E_{-i} = F_i`.

The sequence is the list `s` of its letters `(ε_k, i_k)`, a sign and an index; the empty sequence
is allowed and gives the idempotent `1_λ`.  The weight of the sequence is
`i_X = ε₁ α i₁ + ⋯ + εₘ α iₘ`, the sum of the simple roots `α i = i_X` of its letters taken with
their signs (`UdotOver.wt α s`), and `E_i 1_λ = 1_(λ + i_X) E_i 1_λ` lies in the weight space
`1_(λ + i_X) U̇ 1_λ`: its right weight is `λ` and its left weight is `λ + i_X`.  As an element of
`U̇ = ⨁ 1_μ U̇ 1_λ` it is the class of the word `E_{ε₁ i₁} ⋯ E_{εₘ iₘ}` in that summand, and it
is the product in `U̇` of the generators `E_{ε_k i_k} 1_μ` taken at the weights
`μ = λ + (ε_(k+1) i_(k+1))_X + ⋯ + (εₘ iₘ)_X`.

See more: khovanov-lauda-iii p.10
See more: khovanov-lauda-iii p.10
Convention: the signs +, - are the units 1, -1 of ℤ; the root datum is X with simple roots α i = i_X and coroot pairings h i, as for `Udot.Hom`; U̇ is the direct sum of its weight spaces; E_i 1_λ is the class of the word of the sequence in the summand of right weight λ and left weight λ + i_X. -/
noncomputable def signedMonomial (s : List (ℤˣ × I)) (lam : X) : Total C α h :=
  DirectSum.of (fun p : X × X => Hom C α h p.1 p.2) (lam, lam + UdotOver.wt α s)
    ⟨UdotOver.mkFrom C α h (RatFunc ℚ) indeterminate lam (UdotOver.word (RatFunc ℚ) s),
      Submodule.subset_span ⟨s, rfl, rfl⟩⟩

end Udot

end QuantumGroup
