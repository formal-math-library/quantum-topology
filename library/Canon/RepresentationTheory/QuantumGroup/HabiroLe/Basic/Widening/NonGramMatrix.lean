import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic

namespace QuantumGroup.HabiroLeWidening.NonGramMatrix

open DrinfeldJimbo

/-- At `A = (2 1; 1 2)` the quantum Serre element at `(0, 1)` is `X₁` itself: the exponent
`1 - 2 A₀₁ / A₀₀ = 0`, and the one term is `[0 choose 0] X₀⁰ X₁ X₀⁰`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem serre_nonGram_eq {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (X : Fin 2 → B) :
    DrinfeldJimbo.serre ℚ !![(2 : ℤ), 1; 1, 2] X 0 1 = X 1 := by
  simp [DrinfeldJimbo.serre, balancedBinomial, qBinomial, qBinomialNat]

/-- In `UqRoot ℚ A` at `A = (2 1; 1 2)` the generator `E₁` is `0`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem uqRoot_nonGram_E_one_eq_zero : (E 1 : UqRoot ℚ !![(2 : ℤ), 1; 1, 2]) = 0 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (DrinfeldJimbo.Rel.serre_E (k := ℚ) (A := !![(2 : ℤ), 1; 1, 2])
      (P := !![(2 : ℤ), 1; 1, 2]) (C := 1) (0 : Fin 2) 1 (by decide))
  rw [serre_nonGram_eq, map_zero] at h
  exact h

/-- `A = (2 1; 1 2)` is not the Gram matrix of a Cartan datum: its off-diagonal entry `A₀₁ = 1`
is positive, where a Cartan datum has `A i j ≤ 0` for `i ≠ j`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem nonGram_not_offDiag_nonpos :
    ¬ ∀ i j : Fin 2, i ≠ j → !![(2 : ℤ), 1; 1, 2] i j ≤ 0 := by
  intro h
  have h01 := h 0 1 (by decide)
  simp at h01

/-- The second width: `P` is tied to `A` by nothing. In `DrinfeldJimbo ℚ (2) 0 1`, over the Gram
matrix `(2)` of `sl₂` with the torus pairing `P = 0`, every `K_μ` commutes with `E₀`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem drinfeldJimbo_pairing_zero_K_mul_E (μ : Fin 1 → ℤ) :
    (K μ * E 0 : DrinfeldJimbo ℚ !![(2 : ℤ)] 0 1) = E 0 * K μ := by
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (DrinfeldJimbo.Rel.K_E (k := ℚ) (A := !![(2 : ℤ)]) (P := 0) (C := 1) μ 0)
  simp only [map_mul, map_smul] at h
  rw [h]
  simp

/-- The torus pairing `P = 0` is not the source's pairing `P = A` at `A = (2)`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem pairing_zero_ne_gram : (0 : Matrix (Fin 1) (Fin 1) ℤ) ≠ !![(2 : ℤ)] := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- The probe: `UqRoot ℚ A` at `A = (2 1; 1 2)` has `E₁ = 0`, and `A` breaks the Cartan datum's
clause `A i j ≤ 0` for `i ≠ j`.
Catalogue: qt-def-drinfeld-jimbo-presentation-over-a-gram-matrix. -/
theorem widening_probe :
    (E 1 : UqRoot ℚ !![(2 : ℤ), 1; 1, 2]) = 0 ∧
    ¬ ∀ i j : Fin 2, i ≠ j → !![(2 : ℤ), 1; 1, 2] i j ≤ 0 :=
  ⟨uqRoot_nonGram_E_one_eq_zero, nonGram_not_offDiag_nonpos⟩

end QuantumGroup.HabiroLeWidening.NonGramMatrix
