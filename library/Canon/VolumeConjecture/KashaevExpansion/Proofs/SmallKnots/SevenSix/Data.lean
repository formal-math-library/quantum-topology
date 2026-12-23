import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The reduced sum of the knot `7₆`

The sum over `0 ≤ a, b, d` with `a + b < N` and `b + d < N` of the terms
`(q)_{a+b} (q)_{b+d} (q)_{N-1-b} (q)_{N-1-d}² / ((q)_a³ (q)_b²)` times
`(-1) ^ (a + d) q ^ (a (a + 1) / 2 - a b - d (d + 1) / 2)` at `q = exp (2π i / N)`.  All
boundaries of its range lie below the saddle.

## Main definitions

* `VolumeConjecture.Expansion.SevenSix.sumData`: the data of the sum, in the indices `(a, b, d)`.

## Main results

* `VolumeConjecture.Expansion.SevenSix.mem_indices`: its range.
* `VolumeConjecture.Expansion.SevenSix.summand_eq`: its summand.
-/

noncomputable section

open Canon Canon.QuantumDilog

namespace VolumeConjecture.Expansion.SevenSix

/-- The data of the sum, in the indices `(a, b, d)`.  The multiples of `N` in the phase carry the
sign and choose the branch of the potential that has the saddle. -/
def sumData : DilogData 3 where
  numTerms := 6
  term :=
    ![⟨1, ![1, 1, 0], 0, 0⟩, ⟨1, ![0, 1, 1], 0, 0⟩, ⟨1, ![0, -1, 0], 1, -1⟩,
      ⟨-3, ![1, 0, 0], 0, 0⟩, ⟨-2, ![0, 1, 0], 0, 0⟩, ⟨2, ![0, 0, -1], 1, -1⟩]
  quad := ![![1/2, -1/2, 0], ![-1/2, 0, 0], ![0, 0, -1/2]]
  linN := ![-1/2, 0, 1/2]
  lin := ![1/2, 0, -1/2]

/-- The range is `0 ≤ a, b, d`, `a + b < N` and `b + d < N`. -/
theorem mem_indices {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ sumData.indices N ↔ 0 ≤ k 0 ∧ 0 ≤ k 1 ∧ 0 ≤ k 2 ∧ k 0 + k 1 < N ∧ k 1 + k 2 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq {N : ℕ} (hN : N ≠ 0) (a b d : ℕ) (hb : b < N) (hd : d < N) :
    sumData.summand N ![(a : ℤ), b, d] =
      qPochhammer (root N) (a + b) * qPochhammer (root N) (b + d) *
          qPochhammer (root N) (N - 1 - b) * qPochhammer (root N) (N - 1 - d) ^ 2 /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) b ^ 2) *
        ((-1) ^ (a + d) *
          root N ^ (((a + 1).choose 2 : ℤ) - a * b - ((d + 1).choose 2 : ℤ))) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hphase : Complex.exp (2 * Real.pi * Complex.I / N *
      sumData.phase N fun i => ((![(a : ℤ), b, d] i : ℤ) : ℂ)) =
      (-1) ^ (a + d) *
        root N ^ (((a + 1).choose 2 : ℤ) - a * b - ((d + 1).choose 2 : ℤ)) := by
    have e : 2 * Real.pi * Complex.I / N *
        sumData.phase N (fun i => ((![(a : ℤ), b, d] i : ℤ) : ℂ)) =
        -((a : ℕ) * (Real.pi * Complex.I)) + (d : ℕ) * (Real.pi * Complex.I) +
          ((((a + 1).choose 2 : ℤ) - a * b - ((d + 1).choose 2 : ℤ) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I / N) := by
      push_cast [Nat.cast_choose_two]
      simp [DilogData.phase, sumData, Fin.sum_univ_three]
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← inv_pow, inv_neg, inv_one, ← pow_add, root,
      Complex.exp_int_mul]
  have hab : ((a : ℤ) + b).toNat = a + b := by omega
  have hbd : ((b : ℤ) + d).toNat = b + d := by omega
  have hnb : (-(b : ℤ) + N + -1).toNat = N - 1 - b := by omega
  have hnd : (-(d : ℤ) + N + -1).toNat = N - 1 - d := by omega
  rw [DilogData.summand, hphase]
  congr 1
  show ∏ i : Fin 6, _ = _
  simp [sumData, DilogTerm.index, Fin.sum_univ_three, Fin.prod_univ_six] at hab hbd hnb hnd ⊢
  simp [hab, hbd, hnb, hnd, div_eq_mul_inv]
  ring

end VolumeConjecture.Expansion.SevenSix

end
