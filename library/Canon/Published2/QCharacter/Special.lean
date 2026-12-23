/-
Special modules over quantum affine algebras.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# Special modules

## Main definitions

* `Published2.QCharacter.IsSpecial C q V`: the q-character of `V` has a unique dominant monomial.
-/

namespace Published2.QCharacter

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (V : Type*) [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- A module over a quantum affine algebra is **special** when its q-character has a unique dominant
monomial.

See more: hernandez-kirillov-reshetikhin-conjecture p.9
Convention: a monomial counts with its multiplicity, so the unique one has the coefficient `1`; the page notes that special modules are simple, which, as we formalise it, fails in Lean for `V ⊕ V` otherwise. -/
def IsSpecial : Prop :=
  ∃ m : I × ℂˣ →₀ ℤ, IsDominant m ∧ (qCharacter C q V).coeff m = 1 ∧
    ∀ n, IsDominant n → (qCharacter C q V).coeff n ≠ 0 → n = m

end Published2.QCharacter
