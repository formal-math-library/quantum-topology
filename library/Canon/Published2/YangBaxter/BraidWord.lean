/-
The operator of a braid word on a tensor power.
-/
import Canon.LinearAlgebra.TensorPowerSite

/-!
# The operator of a braid word on a tensor power

An automorphism `R` of `V ⊗ V` turns every word in the Artin generators of the braid group on `n`
strands and their inverses into an automorphism of the tensor power of degree `n` of `V`.  If `R`
satisfies the Yang–Baxter equation this is a representation of the braid group.

## Main definitions

* `Published2.YangBaxter.wordOperator R n w`: the operator of the braid word `w`.
-/

namespace Published2.YangBaxter

open scoped TensorProduct

variable {k : Type*} [CommSemiring k] {V : Type*} [AddCommMonoid V] [Module k V]

/-- The **operator of a braid word** on `n` strands on the tensor power `V^{⊗n}`, for a linear
automorphism `R` of `V ⊗ V`. A letter `(i, true)`, the generator `σ_i`, acts by `R` on the factors
`i` and `i + 1`, a letter `(i, false)`, the inverse of `σ_i`, by the inverse of `R`, and both act as
the identity on the other factors. The operator of a word is the product of those of its letters in
the order of the word, the last letter acting first.

See more: murakami-intro-volume-conjecture p.4
Convention: `R` need not satisfy the Yang–Baxter equation and `V` is any module; the operator belongs to the word, and it depends only on the braid if `R` satisfies this equation; strands are numbered from 0. -/
noncomputable def wordOperator (R : V ⊗[k] V ≃ₗ[k] V ⊗[k] V) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) : Module.End k (⨂[k]^n V) :=
  (w.map fun l => TensorPower.adjacentOperator k V n l.1 (if l.2 then R else R.symm)).prod

end Published2.YangBaxter
