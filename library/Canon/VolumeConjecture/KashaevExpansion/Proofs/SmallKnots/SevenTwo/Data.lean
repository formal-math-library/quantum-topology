import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Exponent
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform

/-!
# The data of the double twist sum of the knot `7₂`

The sum over `0 ≤ t ≤ s ≤ n < N` of
`(q)_n³ / ((q)_{n-s} (q)_t (q)_{s-t}) q ^ (n + s² + s + t² + t)` at `q = exp (2π i / N)`.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.sumData`: the data of the sum, in the indices `(n, s, t)`.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.mem_indices`: its range.
* `VolumeConjecture.Expansion.SevenTwo.summand_eq`: its summand.
* `VolumeConjecture.Expansion.SevenTwo.sum_summand_eq`: it is the double twist sum.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.MelvinMorton (gaussian)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenTwo

/-- The data of the double twist sum of `7₂`, in the indices `(n, s, t)`.  The multiples of `N` in
the phase do not change the summand and choose the branch of the potential that has the saddle. -/
def sumData : DilogData 3 where
  numTerms := 4
  term := ![⟨3, ![1, 0, 0], 0, 0⟩, ⟨-1, ![1, -1, 0], 0, 0⟩, ⟨-1, ![0, 0, 1], 0, 0⟩,
    ⟨-1, ![0, 1, -1], 0, 0⟩]
  quad := ![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  linN := ![-1, -1, -1]
  lin := ![1, 1, 1]

/-- The range is `0 ≤ t ≤ s ≤ n < N`. -/
theorem mem_indices {N : ℕ} {k : Fin 3 → ℤ} :
    k ∈ sumData.indices N ↔ 0 ≤ k 2 ∧ k 2 ≤ k 1 ∧ k 1 ≤ k 0 ∧ k 0 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sumData, DilogTerm.index,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand. -/
theorem summand_eq {N : ℕ} (hN : N ≠ 0) (n s t : ℕ) (hs : s ≤ n) (ht : t ≤ s) :
    sumData.summand N ![(n : ℤ), s, t] =
      qPochhammer (root N) n ^ 3 / (qPochhammer (root N) (n - s) *
          (qPochhammer (root N) t * qPochhammer (root N) (s - t))) *
        root N ^ (n + s ^ 2 + s + t ^ 2 + t) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hphase : Complex.exp (2 * Real.pi * Complex.I / N *
      sumData.phase N fun i => ((![(n : ℤ), s, t] i : ℤ) : ℂ)) =
      root N ^ (n + s ^ 2 + s + t ^ 2 + t) := by
    have e : 2 * Real.pi * Complex.I / N *
        sumData.phase N (fun i => ((![(n : ℤ), s, t] i : ℤ) : ℂ)) =
        ((n + s ^ 2 + s + t ^ 2 + t : ℕ) : ℂ) * (2 * Real.pi * Complex.I / N) +
          ((-(n + s + t : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp [DilogData.phase, sumData, Fin.sum_univ_three]
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, root, Complex.exp_nat_mul]
  have hns : ((n : ℤ) - s).toNat = n - s := by omega
  have hst : ((s : ℤ) - t).toNat = s - t := by omega
  rw [DilogData.summand, hphase]
  congr 1
  show ∏ i : Fin 4, _ = _
  simp [sumData, DilogTerm.index, Fin.sum_univ_three, Fin.prod_univ_four, ← sub_eq_add_neg, hns,
    hst, div_eq_mul_inv]
  ring

/-- The sum of the data is the double twist sum. -/
theorem sum_summand_eq {N : ℕ} (hN : N ≠ 0) :
    ∑ k ∈ sumData.indices N, sumData.summand N k =
      ∑ n ∈ range N, root N ^ n * qPochhammer (root N) n ^ 2 *
        ∑ s ∈ range (n + 1), gaussian (root N) n s * root N ^ (s ^ 2 + s) *
          twistSum (root N) s := by
  simp only [twistSum, mul_sum]
  simp only [sum_sigma']
  refine sum_bij' (i := fun k _ => ⟨(k 0).toNat, (k 1).toNat, (k 2).toNat⟩)
    (j := fun p _ => ![(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)])
    (fun k hk => ?_) (fun p hp => ?_) (fun k hk => ?_) (fun p hp => ?_) fun k hk => ?_
  · have := mem_indices.1 hk
    simp only [mem_sigma, mem_range]
    omega
  · simp only [mem_sigma, mem_range] at hp
    refine mem_indices.2 ?_
    simp
    omega
  · have := mem_indices.1 hk
    funext i
    fin_cases i <;> simp <;> omega
  · simp
  · obtain ⟨h2, h1, h0, hn⟩ := mem_indices.1 hk
    obtain ⟨n, en⟩ := Int.eq_ofNat_of_zero_le (h2.trans (h1.trans h0))
    obtain ⟨s, es⟩ := Int.eq_ofNat_of_zero_le (h2.trans h1)
    obtain ⟨t, et⟩ := Int.eq_ofNat_of_zero_le h2
    have e : k = ![(n : ℤ), (s : ℤ), (t : ℤ)] := funext fun i => by fin_cases i <;> assumption
    subst e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at *
    have hs : s ≤ n := by omega
    have ht : t ≤ s := by omega
    have hlt : n < N := by omega
    have hq := isPrimitiveRoot_root hN
    simp only [Int.toNat_natCast]
    rw [summand_eq hN n s t hs ht, gaussian_eq_div hq hs hlt, gaussian_eq_div hq ht (by omega)]
    have hne := Canon.Kashaev.qPochhammer_ne_zero hq (show s < N by omega)
    simp only [pow_add, div_eq_mul_inv, mul_inv]
    field_simp

end VolumeConjecture.Expansion.SevenTwo

end
