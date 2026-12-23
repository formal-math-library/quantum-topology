/-
The double sum of the knot 5₂ as the sum of dilogarithm data, and its values at the rationals.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Growth
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Values
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.Modularity.Proofs.SummandRoots

/-!
# The data of the double sum of `5₂`

Kashaev's summand `(q)_l² / (q⁻¹)_k q ^ (-k (l + 1))` is
`(q)_l² / (q)_k (-1) ^ k q ^ (k (k + 1) / 2 - k (l + 1))`, so it is the summand of `DilogData` in
the indices `(k, l)`, a symbol of exponent `0` cutting the range `k ≤ l`.  The same sum at
`exp (± 2πix)` gives the values at the rational numbers.

## Main definitions

* `VolumeConjecture.ModularityAux.fiveTwoData`: the data.

## Main results

* `VolumeConjecture.ModularityAux.mem_indices_fiveTwoData`: its range.
* `VolumeConjecture.ModularityAux.sum_fiveTwoData`: its sum is Kashaev's.
* `VolumeConjecture.ModularityAux.potential_fiveTwoData`: its potential is that of `5₂`, up to a
  constant.
* `VolumeConjecture.ModularityAux.value_fiveTwo`, `value_fiveTwo_mirror`.
-/

noncomputable section

open scoped Manifold Real ComplexConjugate

open Complex Finset LaurentPolynomial VolumeConjecture.Expansion

open Canon (qPochhammer)
open Canon.QuantumDilog (root dilog isPrimitiveRoot_root)

namespace VolumeConjecture.ModularityAux

/-- The data of the double sum of `5₂`, in the indices `(k, l)`.  The symbol of exponent `0` cuts
the range `k ≤ l`. -/
def fiveTwoData : DilogData 2 where
  numTerms := 3
  term := ![⟨2, ![0, 1], 0, 0⟩, ⟨-1, ![1, 0], 0, 0⟩, ⟨0, ![-1, 1], 0, 0⟩]
  quad := ![![1/2, -1], ![0, 0]]
  linN := ![1/2, 0]
  lin := ![-1/2, 0]

/-- The range is `0 ≤ k ≤ l < N`. -/
theorem mem_indices_fiveTwoData {N : ℕ} {k : Fin 2 → ℤ} :
    k ∈ fiveTwoData.indices N ↔ 0 ≤ k 0 ∧ k 0 ≤ k 1 ∧ k 1 < N := by
  simp only [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico,
    Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, fiveTwoData, DilogTerm.index,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, Fin.succ_zero_eq_one]
  simp
  omega

/-- The summand is Kashaev's. -/
theorem summand_fiveTwoData {N : ℕ} (hN : N ≠ 0) (k l : ℕ) :
    fiveTwoData.summand N ![(k : ℤ), l] = Canon.FiveTwo.summand N k l := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hq : root N ≠ 0 := (isPrimitiveRoot_root hN).ne_zero hN
  have hc : (((k + 1).choose 2 : ℕ) : ℂ) = (k + 1) * k / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hphase : exp (2 * π * I / N * fiveTwoData.phase N fun i => ((![(k : ℤ), l] i : ℤ) : ℂ)) =
      (-1) ^ k * root N ^ (k + 1).choose 2 * (root N ^ (k * (l + 1)))⁻¹ := by
    rw [← exp_pi_mul_I, ← exp_nat_mul, root, ← exp_nat_mul, ← exp_nat_mul, ← exp_neg, ← exp_add,
      ← exp_add]
    congr 1
    simp [DilogData.phase, fiveTwoData, Fin.sum_univ_two, hc]
    field_simp
    ring
  rw [DilogData.summand, hphase, Canon.FiveTwo.summand,
    Canon.Kashaev.qPochhammer_inv hq]
  show (∏ i : Fin 3, _) * _ = _
  simp [fiveTwoData, DilogTerm.index, Fin.sum_univ_two, Fin.prod_univ_three]
  field_simp
  rw [← pow_mul]
  simp [pow_mul']

/-- The sum of the data is Kashaev's sum. -/
theorem sum_fiveTwoData (N : ℕ) :
    ∑ k ∈ fiveTwoData.indices N, fiveTwoData.summand N k = Canon.FiveTwo.kashaevSum N := by
  rw [Canon.FiveTwo.kashaevSum, Finset.sum_sigma']
  refine sum_bij' (fun k _ => ⟨(k 1).toNat, (k 0).toNat⟩)
    (fun p _ => ![(p.2 : ℤ), p.1]) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := mem_indices_fiveTwoData.1 hk
    simp
    omega
  · intro p hp
    simp [mem_indices_fiveTwoData] at hp ⊢
    omega
  · intro k hk
    have := mem_indices_fiveTwoData.1 hk
    funext i
    fin_cases i <;> simp <;> omega
  · intro p _
    rfl
  · intro k hk
    have h := mem_indices_fiveTwoData.1 hk
    have e : k = ![((k 0).toNat : ℤ), ((k 1).toNat : ℤ)] := by
      funext i
      fin_cases i <;> simp <;> omega
    conv_lhs => rw [e]
    exact summand_fiveTwoData (by omega) _ _

/-- The phase is integral, for `k (k + 1)` is even. -/
theorem hasRootPhase_fiveTwo : HasRootPhase fiveTwoData := fun k => by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (k 0)
  have ht' : (k 0 : ℚ) * ((k 0 : ℚ) + 1) = t + t := mod_cast ht
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, fiveTwoData.quad i j * k i * k j + ∑ i, fiveTwoData.lin i * k i =
        ((t - k 0 * k 1 - k 0 : ℤ) : ℚ) := by
      simp [fiveTwoData, Fin.sum_univ_two]
      linear_combination (1 / 2 : ℚ) * ht'
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, fiveTwoData.linN i * k i = ((k 0 : ℤ) : ℚ) := by
      simp [fiveTwoData, Fin.sum_univ_two]
    rw [h, Int.floor_intCast]

/-- The potential is that of `5₂` less `π i / 4`. -/
theorem potential_fiveTwoData {z : Fin 2 → ℂ} (h : 0 < (z 0).re) (h' : (z 0).re < 1) :
    fiveTwoData.potential z = Canon.FiveTwo.potential (z 0) (z 1) - π * I / 4 := by
  have h₁ := dilog_add_dilog_one_sub h h'
  have h₂ := dilog_add_dilog_one_sub (t := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h₂
  unfold DilogData.potential Canon.FiveTwo.potential DilogTerm.arg
  show -∑ j : Fin 3, _ + _ = _
  simp [fiveTwoData, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [one_div] at h₁ h₂
  linear_combination h₁ - h₂

variable {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The values of `5₂` at the rational numbers**, the closed word being a diagram. -/
theorem value_fiveTwo (hiso : L₀.toSphere.IsotopicB K)
    (hD : Canon.FiveTwo.word.closureDiagram.Represents L₀.toPeriodOne ∨
      Canon.FiveTwo.word.closureDiagram.Represents L₀.toPeriodOne.reverse) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink K x.den) =
      exp (2 * π * I * x) * sumAt fiveTwoData x.den (exp (-(2 * π * I * x))) := by
  refine (eval₂_ofLink_exp_eq hiso (G := fun N z => z⁻¹ * sumAt fiveTwoData N z)
    (fun N hN => mul_mem (inv_mem_rootAlgebra hN self_mem_rootAlgebra)
      (sumAt_mem_rootAlgebra _ hN self_mem_rootAlgebra))
    (fun N hN => ?_) x).trans ?_
  · rw [Expansion.FiveTwo.eval₂_ofLink_word hiso hD hN,
      sumAt_root _ hasRootPhase_fiveTwo (by omega), sum_fiveTwoData]
  · simp only [← exp_neg, neg_neg]

/-- **The values of `5₂` at the rational numbers**, the mirror of the closed word being a
diagram. -/
theorem value_fiveTwo_mirror (hiso : L₀.toSphere.IsotopicB K)
    (hD : Canon.FiveTwo.word.closureDiagram.mirror.Represents L₀.toPeriodOne ∨
      Canon.FiveTwo.word.closureDiagram.mirror.Represents L₀.toPeriodOne.reverse) (x : ℚ) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I * x / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink K x.den) =
      exp (-(2 * π * I * x)) * sumAt fiveTwoData x.den (exp (2 * π * I * x)) := by
  refine (eval₂_ofLink_exp_eq hiso (G := fun N z => z * sumAt fiveTwoData N z⁻¹)
    (fun N hN => mul_mem self_mem_rootAlgebra (sumAt_inv_mem_rootAlgebra _ hN))
    (fun N hN => ?_) x).trans ?_
  · rw [Expansion.FiveTwo.eval₂_ofLink_mirror hiso hD hN, ← sum_fiveTwoData N,
      ← sumAt_root _ hasRootPhase_fiveTwo (by omega), conj_sumAt, conj_root]
  · simp only [← exp_neg, neg_neg]

end VolumeConjecture.ModularityAux

end
