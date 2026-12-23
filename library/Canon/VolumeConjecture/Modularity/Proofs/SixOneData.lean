/-
The double sum of the knot 6₁ as the sum of dilogarithm data.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Potential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Sum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint
import Canon.VolumeConjecture.Modularity.Proofs.SummandRoots

/-!
# The data of the double sum of `6₁`

The summand `(q)_n (q⁻¹)_n [n, k] q ^ (-k (n + 1))` is
`(q)_n³ / ((q)_k (q)_{n-k}) (-1) ^ n q ^ (-n (n + 1) / 2 - k (n + 1))`, so it is the summand of
`DilogData` in the indices `(n, k)`.

## Main definitions

* `VolumeConjecture.ModularityAux.sixOneData`: the data.

## Main results

* `VolumeConjecture.ModularityAux.mem_indices_sixOneData`: its range.
* `VolumeConjecture.ModularityAux.sum_sixOneData`: its sum is the double sum of `6₁`.
* `VolumeConjecture.ModularityAux.potential_sixOneData`: its potential is that of `6₁`, up to a
  constant.
-/

noncomputable section

open scoped Real

open Complex Finset VolumeConjecture.Expansion

open Canon (qPochhammer)
open Canon.QuantumDilog (root dilog isPrimitiveRoot_root)

namespace VolumeConjecture.ModularityAux

/-- The data of the double sum of `6₁`, in the indices `(n, k)`. -/
def sixOneData : DilogData 2 where
  numTerms := 3
  term := ![⟨3, ![1, 0], 0, 0⟩, ⟨-1, ![0, 1], 0, 0⟩, ⟨-1, ![1, -1], 0, 0⟩]
  quad := ![![-1/2, 0], ![-1, 0]]
  linN := ![1/2, 1]
  lin := ![-1/2, -1]

/-- The range is `0 ≤ k ≤ n < N`. -/
theorem mem_indices_sixOneData {N : ℕ} {k : Fin 2 → ℤ} :
    k ∈ sixOneData.indices N ↔ 0 ≤ k 1 ∧ k 1 ≤ k 0 ∧ k 0 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, sixOneData, DilogTerm.index,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand is that of the double sum. -/
theorem summand_sixOneData {N : ℕ} (hN : N ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    sixOneData.summand N ![(n : ℤ), k] = Canon.SixOne.summand N n k := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hq : root N ≠ 0 := (isPrimitiveRoot_root hN).ne_zero hN
  have hc : (((n + 1).choose 2 : ℕ) : ℂ) = (n + 1) * n / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hphase : exp (2 * π * I / N * sixOneData.phase N fun i => ((![(n : ℤ), k] i : ℤ) : ℂ)) =
      (-1) ^ n * (root N ^ (n + 1).choose 2)⁻¹ * (root N ^ (k * (n + 1)))⁻¹ := by
    rw [show ((-1 : ℂ) ^ n) = exp ((n : ℕ) * (π * I)) * exp ((k : ℕ) * (2 * π * I)) by
      rw [exp_nat_mul, exp_nat_mul, exp_pi_mul_I, exp_two_pi_mul_I, one_pow, mul_one], root,
      ← exp_nat_mul, ← exp_nat_mul, ← exp_neg, ← exp_neg, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    simp [DilogData.phase, sixOneData, Fin.sum_univ_two, hc]
    field_simp
    ring
  have hnk : (-(k : ℤ) + n).toNat = n - k := by omega
  have hnk' : ((n : ℤ) + -k).toNat = n - k := by omega
  rw [DilogData.summand, hphase, Canon.SixOne.summand, Canon.Kashaev.qPochhammer_inv hq]
  show (∏ i : Fin 3, _) * _ = _
  simp [sixOneData, DilogTerm.index, Fin.sum_univ_two, Fin.prod_univ_three, ← sub_eq_add_neg,
    div_eq_mul_inv] at hnk hnk' ⊢
  ring

/-- The sum of the data is the double sum. -/
theorem sum_sixOneData (N : ℕ) :
    ∑ k ∈ sixOneData.indices N, sixOneData.summand N k = Canon.SixOne.kashaevSum N := by
  rw [Canon.SixOne.kashaevSum, Finset.sum_sigma']
  refine sum_bij' (fun k _ => ⟨(k 0).toNat, (k 1).toNat⟩)
    (fun p _ => ![(p.1 : ℤ), p.2]) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := mem_indices_sixOneData.1 hk
    simp
    omega
  · intro p hp
    simp [mem_indices_sixOneData] at hp ⊢
    omega
  · intro k hk
    have := mem_indices_sixOneData.1 hk
    funext i
    fin_cases i <;> simp <;> omega
  · intro p _
    rfl
  · intro k hk
    have h := mem_indices_sixOneData.1 hk
    have e : k = ![((k 0).toNat : ℤ), ((k 1).toNat : ℤ)] := by
      funext i
      fin_cases i <;> simp <;> omega
    conv_lhs => rw [e]
    exact summand_sixOneData (by omega) (by omega)

/-- The phase is integral, for `n (n + 1)` is even. -/
theorem hasRootPhase_sixOne : HasRootPhase sixOneData := fun k => by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (k 0)
  have ht' : (k 0 : ℚ) * ((k 0 : ℚ) + 1) = t + t := mod_cast ht
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, sixOneData.quad i j * k i * k j + ∑ i, sixOneData.lin i * k i =
        ((-t - k 1 * k 0 - k 1 : ℤ) : ℚ) := by
      simp [sixOneData, Fin.sum_univ_two]
      linear_combination (-1 / 2 : ℚ) * ht'
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, sixOneData.linN i * k i = ((k 0 + 2 * k 1 : ℤ) : ℚ) := by
      simp [sixOneData, Fin.sum_univ_two]
      ring
    rw [h, Int.floor_intCast]

/-- The potential is that of `6₁` plus `π i / 4`. -/
theorem potential_sixOneData {z : Fin 2 → ℂ} (h : 0 < (z 0).re) (h' : (z 0).re < 1) :
    sixOneData.potential z = Canon.SixOne.potential (z 0) (z 1) + π * I / 4 := by
  have h₁ := dilog_add_dilog_one_sub h h'
  have h₂ := dilog_add_dilog_one_sub (t := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h₂
  unfold DilogData.potential Canon.SixOne.potential DilogTerm.arg
  show -∑ j : Fin 3, _ + _ = _
  simp [sixOneData, Fin.sum_univ_three, Fin.sum_univ_two, ← sub_eq_add_neg]
  simp only [one_div] at h₁ h₂
  linear_combination h₂ - h₁

end VolumeConjecture.ModularityAux

end
