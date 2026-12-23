import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.EvenExponents
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour

/-!
# The even Kirby bracket depends only on the fourth power of the root

The even colours are made of evenly many parallels, so the exponents of the even Kirby bracket are
divisible by four.

## Main result

* `Canon.LinkDiagram.bracketEval_evenKirbyBracket_congr`
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon

/-- A Laurent polynomial with exponents divisible by four sees only the fourth power of `A`. -/
theorem bracketEval_congr_of_coeff {p : ℤ[T;T⁻¹]} {a b : ℂˣ} (hab : a ^ 4 = b ^ 4)
    (hp : ∀ e : ℤ, ¬ (4 : ℤ) ∣ e → p.coeff e = 0) : bracketEval a p = bracketEval b p := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨k, rfl⟩ : (4 : ℤ) ∣ e := by_contra fun h => Finsupp.mem_support_iff.1 he (hp e h)
  simp only [bracketEval, single_eq_C_mul_T, eval₂_C_mul_T]
  rw [zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, hab]

namespace LinkDiagram

/-- The bracket of a cable with evenly many parallels sees only the fourth power of `A`. -/
theorem bracketEval_kauffmanBracket_cable_congr (D : LinkDiagram) {j : D.Component → ℕ}
    (hj : ∀ i, Even (j i)) {a b : ℂˣ} (hab : a ^ 4 = b ^ 4) :
    bracketEval a (D.cable j).kauffmanBracket = bracketEval b (D.cable j).kauffmanBracket :=
  bracketEval_congr_of_coeff hab fun e he =>
    (D.parityShading j hj).coeff_kauffmanBracket_eq_zero fun h => he
      (by have := four_dvd_numCrossings_add_stateCircles_cable hj; omega)

/-- The even Kirby bracket sees only the fourth power of `A`. -/
theorem bracketEval_evenKirbyBracket_congr (D : LinkDiagram) (r : ℕ) {a b : ℂˣ}
    (hab : a ^ 4 = b ^ 4) :
    bracketEval a (D.evenKirbyBracket r) = bracketEval b (D.evenKirbyBracket r) := by
  have hsupp : ∀ i m : ℕ, (Polynomial.Chebyshev.S ℤ ((2 * i : ℕ) : ℤ)).coeff m ≠ 0 → Even m :=
    fun i m h => by
      have := two_dvd_of_coeff_chebyshevS_ne_zero _ m h
      rw [Nat.even_iff]
      omega
  have hδ : bracketEval a circleValue ^ 2 = bracketEval b circleValue ^ 2 := by
    rw [← map_pow, ← map_pow]
    refine bracketEval_congr_of_coeff hab fun e he => ?_
    rw [show (circleValue ^ 2 : ℤ[T;T⁻¹]) = T 4 + T 0 + T 0 + T (-4) by
      rw [circleValue, show (4 : ℤ) = 2 + 2 from rfl, T_add, neg_add, T_add,
        show (0 : ℤ) = 2 + -2 from rfl, T_add]
      ring]
    have h4 : (4 : ℤ) ≠ e := by rintro rfl; simp at he
    have h0 : (0 : ℤ) ≠ e := by rintro rfl; simp at he
    have h4' : (-4 : ℤ) ≠ e := by rintro rfl; simp at he
    simp only [T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_of_ne' h4, Finsupp.single_eq_of_ne' h0,
      Finsupp.single_eq_of_ne' h4', add_zero]
  have hunknot : ∀ i : ℕ,
      bracketEval a (unknotColourValue (2 * i)) = bracketEval b (unknotColourValue (2 * i)) := by
    intro i
    rw [unknotColourValue, ← Polynomial.Chebyshev.map_S (algebraMap ℤ ℤ[T;T⁻¹]),
      Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨k, rfl⟩ := hsupp i m (Polynomial.mem_support_iff.1 hm)
    simp only [map_mul, map_pow, ← two_mul, pow_mul, hδ, eq_intCast, map_intCast]
  simp only [evenKirbyBracket, coloredBracket, decoratedBracket, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hunknot]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  · simp [bracketEval]
  · refine bracketEval_kauffmanBracket_cable_congr D (fun i => hsupp (c i) _ ?_) hab
    have := Polynomial.mem_support_iff.1 (Fintype.mem_piFinset.1 hj i)
    simpa using this

end LinkDiagram

end Canon
