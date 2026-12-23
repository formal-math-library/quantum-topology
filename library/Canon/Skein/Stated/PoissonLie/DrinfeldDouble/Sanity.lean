/-
Tests of the Drinfeld double of SL₂.
-/
import Canon.Skein.Stated.PoissonLie.DrinfeldDouble
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Tests of the Drinfeld double of `SL₂`

The diagonal of the Drinfeld double is the Poisson-Lie group `SL₂^D`. The bracket vanishes at the
identity, and it has a Casimir that is not a constant. The Heisenberg double has neither property.
-/

noncomputable section

open MvPolynomial Matrix.SpecialLinearGroup

namespace ComplementaryLemmas.DrinfeldDouble

variable (R : Type) [CommRing R] [Invertible (2 : R)]

/-- The brackets of `a₀` with the entries `a₁`, `b₁` and `d₁` of the second matrix. -/
theorem bracket_mixed :
    drinfeldDoubleBracket R (X (0, 0, 0)) (X (1, 0, 0)) = 0 ∧
      drinfeldDoubleBracket R (X (0, 0, 0)) (X (1, 0, 1)) =
        X (0, 0, 0) * X (1, 0, 1) - 2 * (X (0, 0, 1) * X (1, 0, 0)) ∧
      drinfeldDoubleBracket R (X (0, 0, 0)) (X (1, 1, 1)) = -2 * (X (0, 0, 1) * X (1, 1, 0)) := by
  simp [bracket_X_X R (Fin.zero_le 1)]

/-- On the diagonal `N(0) = N(1)` the bracket is that of `SL₂^D`: the diagonal embedding of `SL₂^D`
into its double is a Poisson map. -/
theorem bracket_diagonal (x y : Fin 2 × Fin 2 × Fin 2) :
    rename (fun v => ((), v.2)) (drinfeldDoubleBracket R (X x) (X y)) =
      drinfeldBracket R (X ((), x.2)) (X ((), y.2)) := by
  have h (a b : Fin 2) (hab : a ≤ b) (p q : Fin 2 × Fin 2) :
      rename (fun v => ((), v.2)) (drinfeldDoubleBracket R (X (a, p)) (X (b, q))) =
        drinfeldBracket R (X ((), p)) (X ((), q)) := by
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    rw [bracket_X_X R hab, drinfeldBracket, bivectorBracket_X_X, Aux.sklyaninBivector_classicalRPlus,
      if_pos le_rfl]
    simp only [map_add, map_sub, apply_ite (rename _), map_neg, map_mul, rename_X, map_zero,
      map_ofNat]
  obtain ⟨a, p⟩ := x
  obtain ⟨b, q⟩ := y
  obtain hab | hab := le_total a b
  · exact h a b hab p q
  · rw [bracket_swap, map_neg, h b a hab q p, drinfeldBracket,
      bivectorBracket_swap (Aux.sklyaninBivector_swap R), neg_neg]

/-- The bracket of any two functions vanishes at the identity. -/
theorem bracket_one (f g : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) :
    eval (fun x => if x.2.1 = x.2.2 then 1 else 0) (drinfeldDoubleBracket R f g) = 0 := by
  have h (a b : Fin 2) (hab : a ≤ b) (p q : Fin 2 × Fin 2) :
      eval (fun x => if x.2.1 = x.2.2 then 1 else 0)
        (drinfeldDoubleBracket R (X (a, p)) (X (b, q))) = 0 := by
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    rw [bracket_X_X R hab]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  have h' (x y : Fin 2 × Fin 2 × Fin 2) : eval (fun x => if x.2.1 = x.2.2 then 1 else 0)
      (drinfeldDoubleBracket R (X x) (X y)) = 0 := by
    obtain hxy | hxy := le_total x.1 y.1
    · exact h _ _ hxy _ _
    · rw [bracket_swap, map_neg, h _ _ hxy _ _, neg_zero]
  simp only [drinfeldDoubleBracket, bivectorBracket_X_X] at h'
  simp [drinfeldDoubleBracket, bivectorBracket, h']

/-- For matrices of determinant one the sum of the diagonal entries of `N(1)⁻¹ N(0)` is
`a₀ d₁ + d₀ a₁ - b₀ c₁ - c₀ b₁`. It is a Casimir of the Drinfeld double. -/
theorem bracket_pairing (f : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) :
    drinfeldDoubleBracket R f (X (0, 0, 0) * X (1, 1, 1) + X (0, 1, 1) * X (1, 0, 0) -
      X (0, 0, 1) * X (1, 1, 0) - X (0, 1, 0) * X (1, 0, 1)) = 0 := by
  obtain ⟨B, hB⟩ := exists_biadditive R
  refine bivectorBracket_eq_zero_of_X_left (fun x => ?_) f
  have h := entry_pairing (B := B) (x := fun a i j => X (a, i, j))
    (fun f g h => by simp only [hB, drinfeldDoubleBracket, bivectorBracket_mul_right])
    (fun a i j k l => by rw [hB, bracket_X_X R le_rfl])
    (fun i j k l => by rw [hB, bracket_X_X R (Fin.zero_le 1)])
    (fun i j k l => by rw [hB, hB, bracket_swap]) x.1 x.2.1 x.2.2
  rwa [hB] at h

/-- The bracket of the classes of `a₀` and `b₁` on `SL₂ × SL₂`. -/
theorem poissonAlgebra_bracket_mk :
    (drinfeldDoublePoissonAlgebra R).bracket (Ideal.Quotient.mk _ (X (0, 0, 0)))
      (Ideal.Quotient.mk _ (X (1, 0, 1))) =
      Ideal.Quotient.mk _ (X (0, 0, 0) * X (1, 0, 1) - 2 * (X (0, 0, 1) * X (1, 0, 0))) :=
  congrArg (Ideal.Quotient.mk _) (bracket_mixed R).2.1

end ComplementaryLemmas.DrinfeldDouble

end
