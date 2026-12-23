import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Series

/-!
# Sums of exponentially small terms

A sum of polynomially many terms, each exponentially smaller than `exp (N ς)` up to a power of
`N`, is negligible against it.  This discards the lattice points away from the saddle.

## Main results

* `VolumeConjecture.Expansion.isNegligible_sum_div_exp`: the sum over the points left out is
  negligible.
-/

noncomputable section

open Filter Finset

namespace VolumeConjecture.Expansion

/-- A sum of polynomially many terms, each exponentially smaller than `exp (N ς)`, is
negligible against it. -/
theorem isNegligible_sum_div_exp {ι : Type*} {T : ℕ → Finset ι} {g : ℕ → ι → ℂ} {ς : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (C C' : ℝ) (p q : ℕ)
    (hT : ∀ᶠ N : ℕ in atTop, ((T N).card : ℝ) ≤ C * (N : ℝ) ^ p)
    (hg : ∀ᶠ N : ℕ in atTop, ∀ k ∈ T N, ‖g N k‖ ≤ C' * (N : ℝ) ^ q * Real.exp (N * (ς.re - δ))) :
    IsNegligible fun N => (∑ k ∈ T N, g N k) / Complex.exp (N * ς) := by
  refine isNegligible_of_norm_le hδ (|C| * |C'|) (p + q) ?_
  filter_upwards [hT, hg] with N hN hN'
  rw [norm_div, Complex.norm_exp, div_le_iff₀ (Real.exp_pos _)]
  refine (norm_sum_le_of_le _ hN').trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc _ (Real.exp _), ← Real.exp_add]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rw [show -δ * N + N * ς.re = N * (ς.re - δ) by ring, pow_add]
  calc ((T N).card : ℝ) * (C' * (N : ℝ) ^ q * Real.exp (N * (ς.re - δ)))
      ≤ (|C| * (N : ℝ) ^ p) * (|C'| * (N : ℝ) ^ q * Real.exp (N * (ς.re - δ))) := by
        refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hN.trans ?_) (by positivity))
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (Real.exp_nonneg _)
        · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = _ := by ring

end VolumeConjecture.Expansion

end
