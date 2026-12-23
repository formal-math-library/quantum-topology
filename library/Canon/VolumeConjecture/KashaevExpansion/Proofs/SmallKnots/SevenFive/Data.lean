import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The reduced sum of the knot `7₅`

The sum over `0 ≤ a ≤ b < N` and `0 ≤ d ≤ b` of the terms
`(q)_b³ (q)_{N-1-d} / ((q)_a³ (q)_{b-a}) q ^ (a² - a b - b d - d)` at `q = exp (2π i / N)`.  All
boundaries of its range lie below the saddle.

## Main definitions

* `VolumeConjecture.Expansion.SevenFive.sumData`: the data of the sum, in the indices `(a, b, d)`.

## Main results

* `VolumeConjecture.Expansion.SevenFive.mem_indices`: its range.
* `VolumeConjecture.Expansion.SevenFive.summand_eq`: its summand.
-/

noncomputable section

open Canon Canon.QuantumDilog

namespace VolumeConjecture.Expansion.SevenFive

/-- The data of the sum, in the indices `(a, b, d)`.  The last symbol has exponent `0` and only
cuts the range.  The multiple of `N` in the phase does not change the summand and chooses the
branch of the potential that has the saddle. -/
def sumData : DilogData 3 where
  numTerms := 5
  term :=
    ![⟨3, ![0, 1, 0], 0, 0⟩, ⟨-3, ![1, 0, 0], 0, 0⟩, ⟨-1, ![-1, 1, 0], 0, 0⟩,
      ⟨1, ![0, 0, -1], 1, -1⟩, ⟨0, ![0, 1, -1], 0, 0⟩]
  quad := ![![1, -1/2, 0], ![-1/2, 0, -1/2], ![0, -1/2, 0]]
  linN := ![0, 0, 1]
  lin := ![0, 0, -1]

/-- The range is `0 ≤ a ≤ b < N` and `0 ≤ d ≤ b`. -/
theorem mem_indices {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ sumData.indices N ↔ 0 ≤ k 0 ∧ k 0 ≤ k 1 ∧ 0 ≤ k 2 ∧ k 2 ≤ k 1 ∧ k 1 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq {N : ℕ} (hN : N ≠ 0) (a b d : ℕ) (hd : d < N) :
    sumData.summand N ![(a : ℤ), b, d] =
      qPochhammer (root N) b ^ 3 * qPochhammer (root N) (N - 1 - d) /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) (b - a)) *
        root N ^ ((a : ℤ) ^ 2 - a * b - b * d - d) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hphase : Complex.exp (2 * Real.pi * Complex.I / N *
      sumData.phase N fun i => ((![(a : ℤ), b, d] i : ℤ) : ℂ)) =
      root N ^ ((a : ℤ) ^ 2 - a * b - b * d - d) := by
    have e : 2 * Real.pi * Complex.I / N *
        sumData.phase N (fun i => ((![(a : ℤ), b, d] i : ℤ) : ℂ)) =
        (((a : ℤ) ^ 2 - a * b - b * d - d : ℤ) : ℂ) * (2 * Real.pi * Complex.I / N) +
          (d : ℕ) * (2 * Real.pi * Complex.I) := by
      simp [DilogData.phase, sumData, Fin.sum_univ_three]
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, root, Complex.exp_int_mul]
  have hnd : ((-1 : ℤ) * d + N + -1).toNat = N - 1 - d := by omega
  rw [DilogData.summand, hphase]
  congr 1
  show ∏ i : Fin 5, _ = _
  simp [sumData, DilogTerm.index, Fin.sum_univ_three, Fin.prod_univ_five, neg_add_eq_sub]
    at hnd ⊢
  simp [hnd, div_eq_mul_inv]
  ring

end VolumeConjecture.Expansion.SevenFive

end
