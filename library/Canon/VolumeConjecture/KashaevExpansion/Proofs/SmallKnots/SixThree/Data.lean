import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The reduced sum of the knot `6₃`

The sum that Kashaev's R-matrix gives for the word below: over `0 ≤ a`, `0 ≤ b ≤ c` with
`a + c < N` the terms
`(q)_{N-1-a} (q)_{N-1-b}² / ((q)_a (q)_c (q)_{c-b}) (-1)^c q ^ (c (c + 1) / 2 - a b - b c - b)` at
`q = exp (2π i / N)`.

## Main definitions

* `VolumeConjecture.Expansion.SixThree.braidWord`: the word.
* `VolumeConjecture.Expansion.SixThree.sumData`: the data of the sum, in the indices `(a, b, c)`.

## Main results

* `VolumeConjecture.Expansion.SixThree.mem_indices`: its range.
* `VolumeConjecture.Expansion.SixThree.summand_eq`: its summand.
-/

noncomputable section

open Canon Canon.QuantumDilog

namespace VolumeConjecture.Expansion.SixThree

/-- A word whose closure is `6₃` up to mirror image and reversal. -/
def braidWord : List (Fin (3 - 1) × Bool) :=
  [(1, true), (1, true), (0, false), (0, false), (1, true), (0, false)]

/-- The data of the sum, in the indices `(a, b, c)`.  The last symbol has exponent `0` and only
cuts the range.  The multiples of `N` in the phase do not change the summand and choose the
branch of the potential that has the saddle. -/
def sumData : DilogData 3 where
  numTerms := 6
  term :=
    ![⟨1, ![-1, 0, 0], 1, -1⟩, ⟨2, ![0, -1, 0], 1, -1⟩, ⟨-1, ![1, 0, 0], 0, 0⟩,
      ⟨-1, ![0, 0, 1], 0, 0⟩, ⟨-1, ![0, -1, 1], 0, 0⟩, ⟨0, ![-1, 0, -1], 1, -1⟩]
  quad := ![![0, -1, 0], ![0, 0, -1], ![0, 0, 1/2]]
  linN := ![0, 1, -1/2]
  lin := ![0, -1, 1/2]

/-- The range is `0 ≤ a`, `0 ≤ b ≤ c` and `a + c < N`. -/
theorem mem_indices {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ sumData.indices N ↔ 0 ≤ k 0 ∧ 0 ≤ k 1 ∧ k 1 ≤ k 2 ∧ k 0 + k 2 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq {N : ℕ} (hN : N ≠ 0) (a b c : ℕ) (hc : a + c < N) :
    sumData.summand N ![(a : ℤ), b, c] =
      qPochhammer (root N) (N - 1 - a) * qPochhammer (root N) (N - 1 - b) ^ 2 /
          (qPochhammer (root N) a * qPochhammer (root N) c * qPochhammer (root N) (c - b)) *
        ((-1) ^ c * Complex.exp (2 * Real.pi * Complex.I / N *
          (c * (c + 1) / 2 - a * b - b * c - b : ℂ))) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hphase : Complex.exp (2 * Real.pi * Complex.I / N *
      sumData.phase N fun i => ((![(a : ℤ), b, c] i : ℤ) : ℂ)) =
      (-1) ^ c * Complex.exp (2 * Real.pi * Complex.I / N *
          (c * (c + 1) / 2 - a * b - b * c - b : ℂ)) := by
    have e : 2 * Real.pi * Complex.I / N *
        sumData.phase N (fun i => ((![(a : ℤ), b, c] i : ℤ) : ℂ)) =
        (b : ℕ) * (2 * Real.pi * Complex.I) + -((c : ℕ) * (Real.pi * Complex.I)) +
          2 * Real.pi * Complex.I / N * (c * (c + 1) / 2 - a * b - b * c - b : ℂ) := by
      simp [DilogData.phase, sumData, Fin.sum_univ_three]
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul, Complex.exp_pi_mul_I,
      ← inv_pow, inv_neg, inv_one]
  have hna : ((-1 : ℤ) * a + N + -1).toNat = N - 1 - a := by omega
  have hnb : ((-1 : ℤ) * b + N + -1).toNat = N - 1 - b := by omega
  rw [DilogData.summand, hphase]
  congr 1
  show ∏ i : Fin 6, _ = _
  simp [sumData, DilogTerm.index, Fin.sum_univ_three, Fin.prod_univ_six, neg_add_eq_sub]
    at hna hnb ⊢
  simp [hna, hnb, div_eq_mul_inv]
  ring

end VolumeConjecture.Expansion.SixThree

end
