/-
Checks of the coefficients of the plethysm of a Schur function with a power sum.
-/
import Canon.Lemmas.Checks.PowerSumPlethysm
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.Published2.Plethysm

/-!
# Checks of the plethysm of a Schur function with a power sum

In `n` variables the coefficients expand `s_λ(x₁ ^ m, …, x_n ^ m)` in Schur polynomials.  They
vanish unless `ν` has `m |λ|` boxes, are those of the identity for `m = 1`, and compose.  For one
box and `m = 2` they are `1` on a row and `-1` on a column.
-/

namespace Published2.PlethysmSanity

open MvPolynomial SymmetricFunction YoungDiagram
open TopologicalVertex (toVariables)

variable {m : ℕ} (hm : 0 < m)

/-- Any endomorphism with `p_k ↦ p_(m k)` computes the coefficients. -/
theorem plethysmCoeff_eq_repr {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (h : IsPowerSumPlethysm m ψ) (lam nu : YoungDiagram) :
    plethysmCoeff hm lam nu = (schurBasis ℤ).repr (ψ (schur ℤ lam)) nu := by
  rw [plethysmCoeff, (existsUnique_isPowerSumPlethysm hm).choose_spec.2 ψ h]

/-- The expansion of the image of `s_λ` under an endomorphism with `p_k ↦ p_(m k)`. -/
theorem plethysm_schur {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ} (h : IsPowerSumPlethysm m ψ)
    (lam : YoungDiagram) : ∃ s : Finset YoungDiagram, (∀ nu ∉ s, plethysmCoeff hm lam nu = 0) ∧
      ψ (schur ℤ lam) = ∑ nu ∈ s, plethysmCoeff hm lam nu • schur ℤ nu := by
  refine ⟨((schurBasis ℤ).repr (ψ (schur ℤ lam))).support, fun nu hnu => ?_, ?_⟩
  · rw [plethysmCoeff_eq_repr hm h]
    exact Finsupp.notMem_support_iff.1 hnu
  · conv_lhs => rw [← (schurBasis ℤ).linearCombination_repr (ψ (schur ℤ lam))]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun nu _ => by rw [plethysmCoeff_eq_repr hm h, schurBasis_apply]

/-- In `n` variables: `s_λ(x₁ ^ m, …, x_n ^ m)` is the combination of the Schur polynomials
`s_ν(x₁, …, x_n)` with these coefficients. -/
theorem expand_schur (n : ℕ) (lam : YoungDiagram) :
    expand m (toVariables ℤ n (schur ℤ lam)) =
      ∑ᶠ nu, plethysmCoeff hm lam nu • toVariables ℤ n (schur ℤ nu) := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isPowerSumPlethysm hm
  obtain ⟨s, hs, h⟩ := plethysm_schur hm hψ lam
  rw [← (Checks.PowerSumPlethysm.isPowerSumPlethysm_iff hm).1 hψ, h, map_sum,
    finsum_eq_sum_of_support_subset _ (s := s) fun nu hnu => by
      by_contra hc
      exact hnu (by simp [hs nu hc])]
  exact Finset.sum_congr rfl fun nu _ => map_zsmul _ _ _

/-- Only diagrams with `m |λ|` boxes occur. -/
theorem plethysmCoeff_eq_zero {lam nu : YoungDiagram} (h : nu.cells.card ≠ m * lam.cells.card) :
    plethysmCoeff hm lam nu = 0 := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isPowerSumPlethysm hm
  obtain ⟨c, hc, hc'⟩ := exists_isPowerSumPlethysm_schur_eq hm lam
  have h1 : ψ (schur ℤ lam) = Finsupp.linearCombination ℤ (schurBasis ℤ) c := by
    rw [hc' ψ hψ, Finsupp.linearCombination_apply]
    simp only [schurBasis_apply]
  rw [plethysmCoeff_eq_repr hm hψ, h1, (schurBasis ℤ).repr_linearCombination]
  exact Finsupp.notMem_support_iff.1 fun hn => h (hc nu hn)

/-- For `m = 1` the plethysm changes nothing. -/
theorem plethysmCoeff_one (lam nu : YoungDiagram) [Decidable (lam = nu)] :
    plethysmCoeff one_pos lam nu = if lam = nu then 1 else 0 := by
  have h : IsPowerSumPlethysm 1 (RingHom.id (MvPolynomial ℕ ℤ)) := fun k _ => by simp
  rw [plethysmCoeff_eq_repr _ h, RingHom.id_apply, ← schurBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- The plethysm of `s_λ` with `p_m` and then with `p_n` is that with `p_(n m)`. -/
theorem plethysmCoeff_mul {n : ℕ} (hn : 0 < n) (lam nu : YoungDiagram) :
    plethysmCoeff (Nat.mul_pos hn hm) lam nu =
      ∑ᶠ mu, plethysmCoeff hm lam mu * plethysmCoeff hn mu nu := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isPowerSumPlethysm hm
  obtain ⟨φ, hφ, -⟩ := existsUnique_isPowerSumPlethysm hn
  have h : IsPowerSumPlethysm (n * m) (φ.comp ψ) := fun k hk => by
    rw [RingHom.comp_apply, hψ k hk, hφ _ (Nat.mul_pos hm hk), mul_assoc]
  obtain ⟨s, hs, hs'⟩ := plethysm_schur hm hψ lam
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun mu hmu => by
    by_contra hc
    exact hmu (by simp [hs mu hc])]
  rw [plethysmCoeff_eq_repr _ h, RingHom.comp_apply, hs', map_sum, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun mu _ => by
    rw [map_zsmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, plethysmCoeff_eq_repr hn hφ]

/-- `s_(1)[p_2] = s_(2) - s_(1, 1)`. -/
theorem plethysmCoeff_two :
    plethysmCoeff two_pos (ofRowLens [1] (by decide)) (ofRowLens [2] (by decide)) = 1 ∧
      plethysmCoeff two_pos (ofRowLens [1] (by decide)) (ofRowLens [1, 1] (by decide)) = -1 := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isPowerSumPlethysm two_pos
  have h1 : schur ℤ (ofRowLens [1] (by decide)) = X 0 :=
    SmallDiagrams.schur_row_eq_X ℤ
      (SmallDiagrams.colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens])
      (SmallDiagrams.rowLen_eq fun j => by simp [mem_ofRowLens])
  have h2 : schur ℤ (ofRowLens [2] (by decide)) = X 1 :=
    SmallDiagrams.schur_row_eq_X ℤ TwoBoxes.row_values.1 TwoBoxes.row_values.2.1
  have h5 : powerSum ℤ 1 = X 0 := by
    have h := succ_mul_complete ℤ 0
    rw [complete_succ, Finset.sum_range_one, Nat.sub_self, complete_zero, mul_one] at h
    simpa using h.symm
  have h6 : (2 : MvPolynomial ℕ ℤ) * X 1 = X 0 * X 0 + powerSum ℤ 2 := by
    have h := succ_mul_complete ℤ 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self, complete_zero, h5,
      complete_succ, Nat.sub_zero, show ((1 : ℕ) : ℤ) = ((0 + 1 : ℕ) : ℤ) from rfl,
      complete_succ] at h
    simpa using h
  have h3 : ψ (schur ℤ (ofRowLens [1] (by decide))) =
      schurBasis ℤ (ofRowLens [2] (by decide)) - schurBasis ℤ (ofRowLens [1, 1] (by decide)) := by
    have h4 := hψ 1 one_pos
    rw [h5, mul_one] at h4
    rw [schurBasis_apply, schurBasis_apply, h2, TwoBoxes.schur_column, h1, h4]
    linear_combination -h6
  have hne : ofRowLens [2] (by decide) ≠ ofRowLens [1, 1] (by decide) := fun h =>
    absurd (congrArg (fun μ : YoungDiagram => μ.colLen 0) h)
      (by rw [TwoBoxes.row_values.1, TwoBoxes.column_values.1]; decide)
  rw [plethysmCoeff_eq_repr _ hψ, plethysmCoeff_eq_repr _ hψ, h3, map_sub, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm]
  exact ⟨sub_zero _, zero_sub _⟩

end Published2.PlethysmSanity
