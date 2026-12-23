import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket

/-!
# The Kirby colour on the flat unknot

At a primitive `2p`-th root of unity, `p ≥ 3` of either parity, the `⌊(p-1)/2⌋` colours of the
Kirby colour give the flat unknot the number `-p / (A² - A⁻²)²`.

## Main results

* `Canon.LinkDiagram.sq_mul_sum_unknotColourValue_sq`
-/

noncomputable section

namespace Canon.LinkDiagram

open Finset

variable {a : ℂˣ}

/-- At a primitive `2p`-th root, `(A² - A⁻²)² ∑_{i<⌊(p-1)/2⌋} ⟨e_i⟩² = -p`. -/
theorem sq_mul_sum_unknotColourValue_sq {p : ℕ} (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hp : 3 ≤ p) :
    ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 *
        bracketEval a (∑ i ∈ range ((p - 1) / 2), unknotColourValue i ^ 2) = -(p : ℂ) := by
  set q : ℂˣ := a ^ 2 with hqd
  have hq : IsPrimitiveRoot (q : ℂ) p := by
    rw [hqd, Units.val_pow_eq_pow_val]
    exact ha.pow (by omega) rfl
  let f : ℕ → ℂ := fun i => ((q : ℂ) - (q⁻¹ : ℂˣ)) ^ 2 * qInt q ((i : ℤ) + 1) ^ 2
  have hterm : ∀ i : ℕ, ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 *
      bracketEval a (unknotColourValue i ^ 2) = f i := fun i => by
    have e : -(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ) = -((q : ℂ) + (q⁻¹ : ℂˣ)) := by
      simp [hqd, zpow_neg, zpow_ofNat]
      ring
    rw [map_pow, bracketEval_unknotColourValue, e, chebyshevS_eval_neg_eq_qInt q i, mul_pow,
      ← pow_mul, mul_comm i, pow_mul, neg_one_sq, one_pow, one_mul]
    simp [f, hqd]
  rw [map_sum, mul_sum, sum_congr rfl fun i _ => hterm i]
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · have h2 : IsPrimitiveRoot ((q : ℂ) ^ 2) r := hq.pow (by omega) rfl
    rw [show (2 * r - 1) / 2 = r - 1 by omega, ← mul_sum, sq_mul_sum_qInt_sq_of_sq h2 (by omega)]
    push_cast
    ring
  · have key := sq_mul_sum_qInt_sq hq ⟨r, rfl⟩ (by omega)
    rw [show 2 * r + 1 - 1 = 2 * r by omega, mul_sum] at key
    have hq1 : (q : ℂ) ^ (2 * r + 1) = 1 := hq.pow_eq_one
    have hrefl : ∀ i j : ℕ, i + 1 + (j + 1) = 2 * r + 1 → f i = f j := fun i j h => by
      have hn : ∀ k : ℕ, f k = ((q : ℂ) ^ (k + 1) - ((q : ℂ)⁻¹) ^ (k + 1)) ^ 2 := fun k => by
        simp only [f]
        rw [show qInt q ((k : ℤ) + 1) = qNat q (k + 1) by rw [qInt, if_pos (by omega)]; congr 1,
          ← mul_pow, sub_mul_qNat]
        simp
      have h1 : (q : ℂ) ^ (i + 1) * (q : ℂ) ^ (j + 1) = 1 := by rw [← pow_add, h, hq1]
      rw [hn, hn, inv_pow, inv_pow, eq_inv_of_mul_eq_one_right h1, inv_inv]
      ring
    have hhalf : ∑ i ∈ range r, f (r + i) = ∑ i ∈ range r, f i := by
      rw [← sum_range_reflect f r]
      exact sum_congr rfl fun i hi => hrefl _ _ (by have := mem_range.mp hi; omega)
    rw [two_mul r, sum_range_add, hhalf] at key
    rw [show (2 * r + 1 - 1) / 2 = r by omega]
    push_cast
    simp only [f] at key ⊢
    push_cast at key ⊢
    linear_combination key / 2

end Canon.LinkDiagram

end
