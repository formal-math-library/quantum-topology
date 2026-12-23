import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The reduced sum of the knot `7₇`

The sum over `0 ≤ a, b, d, e` with `a + b`, `b + d` and `d + e` below `N` of the terms
`(q)_{a+b} (q)_{d+e} (q)_{b+d} (q)_{N-1-a}² / ((q)_b² (q)_d² (q)_e²)` times
`(-1) ^ (a + e) q ^ (e (e + 1) / 2 - b d - a (a + 1) / 2)` at `q = exp (2π i / N)`.  All
boundaries of its range lie below the saddle.

## Main definitions

* `VolumeConjecture.Expansion.SevenSeven.sumData`: the data, in the indices `(a, b, d, e)`.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.mem_indices`: its range.
* `VolumeConjecture.Expansion.SevenSeven.summand_eq`: its summand.
-/

noncomputable section

open Canon Canon.QuantumDilog

namespace VolumeConjecture.Expansion.SevenSeven

/-- The data of the sum, in the indices `(a, b, d, e)`.  The multiples of `N` in the phase carry
the sign and choose the branch of the potential that has the saddle. -/
def sumData : DilogData 4 where
  numTerms := 7
  term :=
    ![⟨1, ![1, 1, 0, 0], 0, 0⟩, ⟨1, ![0, 0, 1, 1], 0, 0⟩, ⟨1, ![0, 1, 1, 0], 0, 0⟩,
      ⟨2, ![-1, 0, 0, 0], 1, -1⟩, ⟨-2, ![0, 1, 0, 0], 0, 0⟩, ⟨-2, ![0, 0, 1, 0], 0, 0⟩,
      ⟨-2, ![0, 0, 0, 1], 0, 0⟩]
  quad := ![![-1/2, 0, 0, 0], ![0, 0, -1/2, 0], ![0, -1/2, 0, 0], ![0, 0, 0, 1/2]]
  linN := ![1/2, 0, 0, -1/2]
  lin := ![-1/2, 0, 0, 1/2]

/-- The range is `0 ≤ a, b, d, e`, `a + b < N`, `b + d < N` and `d + e < N`. -/
theorem mem_indices {N : ℕ} {k : Fin 4 → ℤ} :
    k ∈ sumData.indices N ↔ 0 ≤ k 0 ∧ 0 ≤ k 1 ∧ 0 ≤ k 2 ∧ 0 ≤ k 3 ∧
      k 0 + k 1 < N ∧ k 1 + k 2 < N ∧ k 2 + k 3 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq {N : ℕ} (hN : N ≠ 0) (a b d e : ℕ) (ha : a < N) :
    sumData.summand N ![(a : ℤ), b, d, e] =
      qPochhammer (root N) (a + b) * qPochhammer (root N) (d + e) *
          qPochhammer (root N) (b + d) * qPochhammer (root N) (N - 1 - a) ^ 2 /
          (qPochhammer (root N) b ^ 2 * qPochhammer (root N) d ^ 2 *
            qPochhammer (root N) e ^ 2) *
        ((-1) ^ (a + e) *
          root N ^ (((e + 1).choose 2 : ℤ) - b * d - ((a + 1).choose 2 : ℤ))) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hphase : Complex.exp (2 * Real.pi * Complex.I / N *
      sumData.phase N fun i => ((![(a : ℤ), b, d, e] i : ℤ) : ℂ)) =
      (-1) ^ (a + e) *
        root N ^ (((e + 1).choose 2 : ℤ) - b * d - ((a + 1).choose 2 : ℤ)) := by
    have h : 2 * Real.pi * Complex.I / N *
        sumData.phase N (fun i => ((![(a : ℤ), b, d, e] i : ℤ) : ℂ)) =
        (a : ℕ) * (Real.pi * Complex.I) + -((e : ℕ) * (Real.pi * Complex.I)) +
          ((((e + 1).choose 2 : ℤ) - b * d - ((a + 1).choose 2 : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I / N) := by
      push_cast [Nat.cast_choose_two]
      simp [DilogData.phase, sumData, Fin.sum_univ_four]
      field_simp
      ring
    rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← inv_pow, inv_neg, inv_one, ← pow_add, root,
      Complex.exp_int_mul]
  have hab : ((a : ℤ) + b).toNat = a + b := by omega
  have hde : ((d : ℤ) + e).toNat = d + e := by omega
  have hbd : ((b : ℤ) + d).toNat = b + d := by omega
  have hna : (-(a : ℤ) + N + -1).toNat = N - 1 - a := by omega
  rw [DilogData.summand, hphase]
  congr 1
  show ∏ i : Fin 7, _ = _
  simp [sumData, DilogTerm.index, Fin.sum_univ_four, Fin.prod_univ_seven] at hab hde hbd hna ⊢
  simp [hab, hde, hbd, hna, div_eq_mul_inv]
  ring

end VolumeConjecture.Expansion.SevenSeven

end
