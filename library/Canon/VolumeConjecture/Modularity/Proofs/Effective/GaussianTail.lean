/-
Tails of the Gaussian in finitely many variables.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.GaussianMoments

/-!
# Tails of a Gaussian in finitely many variables

Explicit bounds of the mass of `exp (-N |y|²/2)` outside a ball, by a Gaussian of lower decay, and
outside slabs `|λ · y| ≤ δ`, by the moments of linear forms with a free order.

## Main results

* `VolumeConjecture.ModularityAux.setIntegral_exp_le_of_le_sqSum`: outside a ball.
* `VolumeConjecture.ModularityAux.setIntegral_exp_le_of_le_abs_linearForm`: outside a slab.
* `VolumeConjecture.ModularityAux.setIntegral_exp_le_of_exists_slab`: outside finitely many slabs.
-/

noncomputable section

open MeasureTheory Finset
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {N : ℝ}

/-- **The mass outside a ball**, with a free share `s` of the decay. -/
theorem setIntegral_exp_le_of_le_sqSum (hN : 0 < N) {s R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hAR : ∀ y ∈ A, R ≤ sqSum y) :
    ∫ y in A, Real.exp (-(N / 2) * sqSum y) ≤
      Real.exp (-((1 - s) * N / 2) * R) * Real.sqrt (2 * π / (s * N)) ^ n := by
  have hi : Integrable fun y : Fin n → ℝ => Real.exp (-(s * N / 2) * sqSum y) := by
    simpa using integrable_monomial_mul_exp (n := n) (mul_pos hs hN) []
  have h1 : Integrable fun y : Fin n → ℝ => Real.exp (-(N / 2) * sqSum y) := by
    simpa using integrable_monomial_mul_exp (n := n) hN []
  calc ∫ y in A, Real.exp (-(N / 2) * sqSum y)
      ≤ ∫ y in A, Real.exp (-((1 - s) * N / 2) * R) * Real.exp (-(s * N / 2) * sqSum y) :=
        setIntegral_mono_on h1.integrableOn (hi.const_mul _).integrableOn hA fun y hy => by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left (hAR y hy)
            (mul_nonneg (sub_nonneg.2 hs1) hN.le)
          linarith
    _ ≤ ∫ y, Real.exp (-((1 - s) * N / 2) * R) * Real.exp (-(s * N / 2) * sqSum y) :=
        setIntegral_le_integral (hi.const_mul _) (Filter.Eventually.of_forall fun y => by
          positivity)
    _ = _ := by rw [integral_const_mul, integral_exp_neg_sqSum]

/-- **The mass outside a slab**, with a free order `2 m` of the moment. -/
theorem setIntegral_exp_le_of_le_abs_linearForm (hN : 0 < N) (lam : Fin n → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (m : ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hAδ : ∀ y ∈ A, δ ≤ |∑ a, lam a * y a|) :
    ∫ y in A, Real.exp (-(N / 2) * sqSum y) ≤
      gaussianMoment (2 * m) * (sqSum lam / (N * δ ^ 2)) ^ m * Real.sqrt (2 * π / N) ^ n := by
  have h1 : Integrable fun y : Fin n → ℝ => Real.exp (-(N / 2) * sqSum y) := by
    simpa using integrable_monomial_mul_exp (n := n) hN []
  have hi := (integrable_linearForm_pow hN lam (2 * m)).const_mul ((δ ^ (2 * m))⁻¹)
  calc ∫ y in A, Real.exp (-(N / 2) * sqSum y)
      ≤ ∫ y in A, (δ ^ (2 * m))⁻¹ *
          ((∑ a, lam a * y a) ^ (2 * m) * Real.exp (-(N / 2) * sqSum y)) :=
        setIntegral_mono_on h1.integrableOn hi.integrableOn hA fun y hy => by
          rw [← mul_assoc]
          refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
          rw [inv_mul_eq_div, one_le_div (by positivity)]
          exact ((pow_le_pow_left₀ hδ.le (hAδ y hy) _)).trans_eq (Even.pow_abs ⟨m, two_mul m⟩ _)
    _ ≤ ∫ y, (δ ^ (2 * m))⁻¹ *
          ((∑ a, lam a * y a) ^ (2 * m) * Real.exp (-(N / 2) * sqSum y)) :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall fun y =>
          mul_nonneg (by positivity)
            (mul_nonneg ((Even.mul_right even_two m).pow_nonneg _) (Real.exp_pos _).le))
    _ = _ := by
      rw [integral_const_mul, integral_linearForm_pow hN, div_pow, mul_pow, ← pow_mul]
      field_simp

/-- The mass of a set that is outside a ball or outside some of finitely many slabs. -/
theorem setIntegral_exp_le_of_exists_slab {ι : Type*} (hN : 0 < N) {s R : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (J : Finset ι) (lam : ι → Fin n → ℝ) {δ : ι → ℝ} (hδ : ∀ j ∈ J, 0 < δ j)
    (m : ι → ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hAR : ∀ y ∈ A, R ≤ sqSum y ∨ ∃ j ∈ J, δ j ≤ |∑ a, lam j a * y a|) :
    ∫ y in A, Real.exp (-(N / 2) * sqSum y) ≤
      Real.exp (-((1 - s) * N / 2) * R) * Real.sqrt (2 * π / (s * N)) ^ n +
        (∑ j ∈ J, gaussianMoment (2 * m j) * (sqSum (lam j) / (N * δ j ^ 2)) ^ m j) *
          Real.sqrt (2 * π / N) ^ n := by
  set g := fun y : Fin n → ℝ => Real.exp (-(N / 2) * sqSum y)
  have hg : Integrable g := by simpa [g] using integrable_monomial_mul_exp (n := n) hN []
  set B := A ∩ {y | R ≤ sqSum y}
  set C := fun j => A ∩ {y : Fin n → ℝ | δ j ≤ |∑ a, lam j a * y a|}
  have hB : MeasurableSet B := hA.inter (measurableSet_le measurable_const (by fun_prop))
  have hC : ∀ j, MeasurableSet (C j) := fun j =>
    hA.inter (measurableSet_le measurable_const (by fun_prop))
  have hpt : ∀ y, A.indicator g y ≤ B.indicator g y + ∑ j ∈ J, (C j).indicator g y := fun y => by
    have h0 : ∀ (D : Set (Fin n → ℝ)), 0 ≤ D.indicator g y := fun D =>
      Set.indicator_nonneg (fun z _ => (Real.exp_pos _).le) y
    by_cases hy : y ∈ A
    · rcases hAR y hy with h | ⟨j, hj, h⟩
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ B from ⟨hy, h⟩)]
        exact le_add_of_nonneg_right (sum_nonneg fun j _ => h0 _)
      · rw [Set.indicator_of_mem hy]
        refine le_add_of_nonneg_of_le (h0 B) ?_
        rw [← Set.indicator_of_mem (show y ∈ C j from ⟨hy, h⟩) g]
        exact single_le_sum (fun i _ => h0 (C i)) hj
    · rw [Set.indicator_of_notMem hy]
      exact add_nonneg (h0 B) (sum_nonneg fun j _ => h0 _)
  have hiC : Integrable fun y => ∑ j ∈ J, (C j).indicator g y :=
    integrable_finsetSum _ fun j _ => hg.indicator (hC j)
  calc ∫ y in A, g y = ∫ y, A.indicator g y := (integral_indicator hA).symm
    _ ≤ ∫ y, B.indicator g y + ∑ j ∈ J, (C j).indicator g y :=
        integral_mono (hg.indicator hA) ((hg.indicator hB).add hiC) hpt
    _ = (∫ y in B, g y) + ∑ j ∈ J, ∫ y in C j, g y := by
        rw [integral_add (hg.indicator hB) hiC, integral_indicator hB,
          integral_finsetSum _ fun j _ => hg.indicator (hC j)]
        simp only [integral_indicator (hC _)]
    _ ≤ _ := by
        rw [sum_mul]
        exact add_le_add (setIntegral_exp_le_of_le_sqSum hN hs hs1 hB fun y hy => hy.2)
          (sum_le_sum fun j hj => setIntegral_exp_le_of_le_abs_linearForm hN (lam j) (hδ j hj) (m j)
            (hC j) fun y hy => hy.2)

end VolumeConjecture.ModularityAux

end
