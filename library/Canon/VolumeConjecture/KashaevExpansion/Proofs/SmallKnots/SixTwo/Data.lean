import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent

/-!
# The reduced sum of the knot `6₂`

The sum to which Kashaev's R-matrix reduces the value at the closure of the word `SixTwo.word`
(up to conjugation and a power of `q`): over
`0 ≤ z ≤ y < N` and `0 ≤ x` with `x + z < N` the terms
`(q)_{N-1-x} (q)_{N-1-z}² / ((q)_x (q)_{y-z} (q)_{N-1-x-z}) q ^ (-(y + 1) z)` at
`q = exp (2π i / N)`.

## Main definitions

* `VolumeConjecture.Expansion.SixTwo.sumData`: the data of the sum, in the indices `(x, y, z)`.

## Main results

* `VolumeConjecture.Expansion.SixTwo.mem_indices`: its range.
* `VolumeConjecture.Expansion.SixTwo.summand_eq`: its summand.
-/

noncomputable section

open Canon Canon.QuantumDilog

namespace VolumeConjecture.Expansion.SixTwo

/-- The data of the sum, in the indices `(x, y, z)`.  The multiple of `N` in the phase does not
change the summand and chooses the branch of the potential that has the saddle. -/
def sumData : DilogData 3 where
  numTerms := 5
  term :=
    ![⟨1, ![-1, 0, 0], 1, -1⟩, ⟨2, ![0, 0, -1], 1, -1⟩, ⟨-1, ![1, 0, 0], 0, 0⟩,
      ⟨-1, ![0, 1, -1], 0, 0⟩, ⟨-1, ![-1, 0, -1], 1, -1⟩]
  quad := ![![0, 0, 0], ![0, 0, -1], ![0, 0, 0]]
  linN := ![0, 0, 1]
  lin := ![0, 0, -1]

/-- The range is `0 ≤ x`, `0 ≤ z ≤ y < N` and `x + z < N`. -/
theorem mem_indices {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ sumData.indices N ↔ 0 ≤ k 0 ∧ 0 ≤ k 2 ∧ k 2 ≤ k 1 ∧ k 1 < N ∧ k 0 + k 2 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq {N : ℕ} (hN : N ≠ 0) (x y z : ℕ) (hx : x + z < N) :
    sumData.summand N ![(x : ℤ), y, z] =
      qPochhammer (root N) (N - 1 - x) * qPochhammer (root N) (N - 1 - z) ^ 2 /
          (qPochhammer (root N) x * qPochhammer (root N) (y - z) *
            qPochhammer (root N) (N - 1 - x - z)) /
        root N ^ ((y + 1) * z) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hphase : Complex.exp (2 * Real.pi * Complex.I / N *
      sumData.phase N fun i => ((![(x : ℤ), y, z] i : ℤ) : ℂ)) =
      (root N ^ ((y + 1) * z))⁻¹ := by
    have e : 2 * Real.pi * Complex.I / N *
        sumData.phase N (fun i => ((![(x : ℤ), y, z] i : ℤ) : ℂ)) =
        (z : ℕ) * (2 * Real.pi * Complex.I) +
          -((((y + 1) * z : ℕ) : ℂ) * (2 * Real.pi * Complex.I / N)) := by
      simp [DilogData.phase, sumData, Fin.sum_univ_three]
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_neg, Complex.exp_nat_mul, root]
  have hnx : ((-1 : ℤ) * x + N + -1).toNat = N - 1 - x := by omega
  have hnz : ((-1 : ℤ) * z + N + -1).toNat = N - 1 - z := by omega
  have hxz : ((-1 : ℤ) * x + (-1) * z + N + -1).toNat = N - 1 - x - z := by omega
  rw [DilogData.summand, hphase, div_eq_mul_inv]
  congr 1
  show ∏ i : Fin 5, _ = _
  simp [sumData, DilogTerm.index, Fin.sum_univ_three, Fin.prod_univ_five, ← sub_eq_add_neg,
    neg_add_eq_sub] at hnx hnz hxz ⊢
  simp [hnx, hnz, hxz, div_eq_mul_inv]
  ring

end VolumeConjecture.Expansion.SixTwo

end
