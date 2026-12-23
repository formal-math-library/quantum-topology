/-
Zagier's strange identity and the quantum modularity of the Kontsevich function: proof.
-/
import Canon.Lemmas.EichlerIntegral.KontsevichModular
import Canon.Lemmas.QuantumModular.Automorphy
import Canon.QuantumModular.Form.Statements

/-!
# Zagier's strange identity: proof
-/

open Filter Topology Complex MatrixGroups EichlerIntegral Finset
open scoped Manifold ContDiff

namespace QuantumModular

/-- The radial limit of the Eichler integral of the eta function is the Kontsevich series, and
the function so given is quantum modular of weight `3/2`.

Route: the theta side of the strange identity is summed at the root of unity
(`EichlerIntegral.sum_thetaCoeff_mul`) and equals the limit of the periodic series by summation
by parts (`EichlerIntegral.tendsto_strange`), instead of deriving the identity from the
two-variable series of Zagier.  The modularity follows from the period integral of the eta
function, which is its own Fourier transform
(`EichlerIntegral.exists_analytic_kontsevichPhi_add`). -/
theorem zagier_strangeIdentity_proved :
    let χ : ℕ → ℂ := fun n =>
      if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0
    let Φ : ℂ → ℂ := fun q => -(1 / 2) * ∑' n : ℕ, (n : ℂ) * χ n * q ^ ((n ^ 2 - 1) / 24)
    let F : ℂ → ℂ := fun ξ =>
      ∑ n ∈ Finset.range (orderOf ξ), ∏ j ∈ Finset.range n, (1 - ξ ^ (j + 1))
    let φ : ℚ → ℂ := fun x => exp (Real.pi * I * x / 12) * F (exp (2 * Real.pi * I * x))
    (∀ n : ℕ, χ n ≠ 0 → n ^ 2 % 24 = 1) ∧
      (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (n : ℂ) * χ n * q ^ ((n ^ 2 - 1) / 24)) ∧
      (∀ ξ : ℂ, IsOfFinOrder ξ →
        (∀ n : ℕ, orderOf ξ ≤ n → ∏ j ∈ Finset.range n, (1 - ξ ^ (j + 1)) = 0) ∧
          Tendsto (fun t : ℝ => Φ (ξ * exp (-(t : ℂ)))) (𝓝[>] 0) (𝓝 (F ξ))) ∧
      (∀ x : ℚ, φ (x + 1) = exp (Real.pi * I / 12) * φ x) ∧
      ∃ g : ℝ → ℂ, AnalyticOnNhd ℝ g {x : ℝ | x ≠ 0} ∧
        ∀ x : ℚ, x ≠ 0 → φ x + (I * x) ^ (-(3 / 2) : ℂ) * φ (-1 / x) = g x := by
  intro χ Φ F φ
  have hχ : ∀ n, χ n = (sign12 n : ℂ) := fun n => by
    simp only [χ, sign12]
    split_ifs <;> simp
  have hφ : ∀ x, φ x = kontsevichPhi x := fun x => by
    simp only [φ, F, kontsevichPhi, ← (Complex.isPrimitiveRoot_exp_rat x).eq_orderOf]
  refine ⟨fun n hn => ?_, fun q hq => ?_, fun ξ hξ => ⟨fun n hn => ?_, ?_⟩, fun x => ?_, ?_⟩
  · have hm : n % 12 = 1 ∨ n % 12 = 11 ∨ n % 12 = 5 ∨ n % 12 = 7 := by
      by_contra h
      refine hn ?_
      simp only [χ]
      rw [if_neg fun h' => h (by omega), if_neg fun h' => h (by omega)]
    rw [Nat.pow_mod]
    obtain h | h | h | h | h | h | h | h : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨
        n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by omega
    all_goals rw [h]
  · refine summable_mul_pow_div hq (d := 24) (by norm_num) (C := 1) (e := 1) fun n => ?_
    simp only [χ]
    split_ifs <;> simp
  · have hpos := hξ.orderOf_pos
    refine prod_eq_zero (mem_range.2 (show orderOf ξ - 1 < n by omega)) ?_
    rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, sub_self]
  · simpa only [Φ, F, hχ, pow_two] using
      tendsto_strange (IsPrimitiveRoot.orderOf ξ) hξ.orderOf_pos
  · rw [hφ, hφ, kontsevichPhi_add_one]
  · obtain ⟨g, hg, hgx⟩ := exists_analytic_kontsevichPhi_add
    exact ⟨g, fun y hy => hg y hy, fun x hx => by rw [hφ, hφ]; exact hgx x hx⟩

end QuantumModular
