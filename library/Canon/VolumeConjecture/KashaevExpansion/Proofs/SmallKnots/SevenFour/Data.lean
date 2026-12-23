import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The double twist sum of the knot `7₄`

The sum over `0 ≤ k, j ≤ n < N` of
`(q)_n⁴ / ((q)_k (q)_{n-k} (q)_j (q)_{n-j}) q ^ (n + k² + k + j² + j)` at `q = exp (2π i / N)`.

## Main definitions

* `VolumeConjecture.Expansion.SevenFour.sumData`: the data of the sum, in the indices `(n, k, j)`.

## Main results

* `VolumeConjecture.Expansion.SevenFour.mem_indices`: its range.
* `VolumeConjecture.Expansion.SevenFour.summand_eq`: its summand.
-/

noncomputable section

open Canon Canon.QuantumDilog

namespace VolumeConjecture.Expansion.SevenFour

/-- The data of the double twist sum of `7₄`, in the indices `(n, k, j)`.  The multiples of `N` in
the phase do not change the summand and choose the branch of the potential that has the saddle. -/
def sumData : DilogData 3 where
  numTerms := 5
  term :=
    ![⟨4, ![1, 0, 0], 0, 0⟩, ⟨-1, ![0, 1, 0], 0, 0⟩, ⟨-1, ![1, -1, 0], 0, 0⟩,
      ⟨-1, ![0, 0, 1], 0, 0⟩, ⟨-1, ![1, 0, -1], 0, 0⟩]
  quad := ![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  linN := ![-1, -1, -1]
  lin := ![1, 1, 1]

/-- The range is `0 ≤ k, j ≤ n < N`. -/
theorem mem_indices {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ sumData.indices N ↔ 0 ≤ k 1 ∧ k 1 ≤ k 0 ∧ 0 ≤ k 2 ∧ k 2 ≤ k 0 ∧ k 0 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq {N : ℕ} (hN : N ≠ 0) (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ n) :
    sumData.summand N ![(n : ℤ), k, j] =
      qPochhammer (root N) n ^ 4 / (qPochhammer (root N) k * qPochhammer (root N) (n - k) *
          (qPochhammer (root N) j * qPochhammer (root N) (n - j))) *
        root N ^ (n + k ^ 2 + k + j ^ 2 + j) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hphase : Complex.exp (2 * Real.pi * Complex.I / N *
      sumData.phase N fun i => ((![(n : ℤ), k, j] i : ℤ) : ℂ)) =
      root N ^ (n + k ^ 2 + k + j ^ 2 + j) := by
    have e : 2 * Real.pi * Complex.I / N *
        sumData.phase N (fun i => ((![(n : ℤ), k, j] i : ℤ) : ℂ)) =
        ((n + k ^ 2 + k + j ^ 2 + j : ℕ) : ℂ) * (2 * Real.pi * Complex.I / N) +
          ((-(n + k + j : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp [DilogData.phase, sumData, Fin.sum_univ_three]
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, root, Complex.exp_nat_mul]
  have hnk : ((n : ℤ) - k).toNat = n - k := by omega
  have hnj : ((n : ℤ) - j).toNat = n - j := by omega
  rw [DilogData.summand, hphase]
  congr 1
  show ∏ i : Fin 5, _ = _
  simp [sumData, DilogTerm.index, Fin.sum_univ_three, Fin.prod_univ_five, ← sub_eq_add_neg, hnk,
    hnj, div_eq_mul_inv]
  ring

end VolumeConjecture.Expansion.SevenFour

end
