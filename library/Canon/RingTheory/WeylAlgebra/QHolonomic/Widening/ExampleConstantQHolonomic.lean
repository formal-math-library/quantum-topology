import Canon.RingTheory.WeylAlgebra.QHolonomic
import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumCyclicDimension

open QWeylAlgebra Polynomial

noncomputable section

namespace ConstantQHolonomic

variable {K : Type*} [Field K] {p : Kˣ}

/-- Constructed example: for `p` of infinite order (not a root of unity), the constant function
`1 : ℕ → K` is q-holonomic.
Catalogue: qt-def-q-holonomic-function. -/
theorem isQHolonomic_one (hp : ¬ IsOfFinOrder p) :
    IsQHolonomic p (fun _ : Fin 1 → ℕ => (1 : K)) := by
  unfold IsQHolonomic
  rw [homologicalDimension_one_nat hp]
  simp

/-- Constructed example: for `p` of infinite order, the constant function `1 : ℤ → K` is
q-holonomic.
Catalogue: qt-def-q-holonomic-function. -/
theorem isQHolonomicInt_one (hp : ¬ IsOfFinOrder p) :
    IsQHolonomicInt p (fun _ : Fin 1 → ℤ => (1 : K)) := by
  unfold IsQHolonomicInt
  rw [homologicalDimension_one_int hp]
  simp

/-- Constructed example over `K = ℚ`, `q = 2`: the constant function `1 : ℕ → ℚ` is q-holonomic,
with homological dimension exactly `1`.
Catalogue: qt-def-q-holonomic-function. -/
theorem isQHolonomic_one_rat :
    IsQHolonomic (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ : Fin 1 → ℕ => (1 : ℚ)) ∧
      homologicalDimension (annihilatorIdeal (actNat (q := Units.mk0 (2 : ℚ) two_ne_zero) ℚ)
        (fun _ : Fin 1 → ℕ => (1 : ℚ))) = 1 :=
  ⟨isQHolonomic_one two_not_isOfFinOrder, homologicalDimension_one_nat two_not_isOfFinOrder⟩

end ConstantQHolonomic
