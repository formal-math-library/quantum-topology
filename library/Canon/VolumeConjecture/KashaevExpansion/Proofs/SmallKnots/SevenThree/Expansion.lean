import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Bounds

/-!
# The expansion of the reduced sum of `7₃`

By the certified bounds at the saddle, `q⁻²` times the sum over the range of the data grows like
`exp (N ς) N ^ (3 / 2)`, `ς` the rate at the saddle, to all orders.

## Main results

* `VolumeConjecture.Expansion.SevenThree.exists_expansion`
-/

noncomputable section

open Filter Asymptotics Finset Complex
open Canon.QuantumDilog (root)
open scoped Real

namespace VolumeConjecture.Expansion.SevenThree

/-- The expansion at the saddle of `q⁻²` times the reduced sum. -/
theorem exists_expansion {u : ℂ} (hu : rootData.IsRoot u) :
    ∃ (a : ℂ) (κ : ℕ → ℂ), a ≠ 0 ∧ ∀ d : ℕ,
      (fun N : ℕ => root N ^ (-2 : ℤ) * (∑ k ∈ sumData.indices N, sumData.summand N k) /
          (exp (N * sumData.rate (saddleData.point u)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * a) -
          (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  have hσ : sumData.signSum = -1 := by
    show ∑ j : Fin 6, _ = _
    simp [sumData, Fin.sum_univ_six]
  obtain ⟨K, R₀, Y, c, r, B⟩ := saddleBounds hu
  obtain ⟨b, hb0, hb⟩ := DilogData.exists_hasExpansion sumData B (by simp [hσ])
  obtain ⟨p, hp0, hp⟩ := exists_hasExpansion_comp_inv
    (G := fun w => exp (-(2 * (2 * π * I)) * w)) (by fun_prop)
  have e : complexPoint (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im) = saddleData.point u := by
    funext i
    simp [re_add_im]
  have h : HasExpansion (fun N : ℕ => root N ^ (-2 : ℤ) *
      (∑ k ∈ sumData.indices N, sumData.summand N k) /
        (exp (N * sumData.rate (saddleData.point u)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) _ :=
    (hp.mul hb).congr' (Eventually.of_forall fun N => by
      simp only [Canon.QuantumDilog.root, ← exp_int_mul, e, mul_div_assoc]
      congr 2
      push_cast
      ring)
  obtain ⟨a, κ, ha, hexp⟩ := h.exists_kashaevForms (by simp [hb0, hp0])
  exact ⟨a, κ, ha, fun d => (hexp d).1⟩

end VolumeConjecture.Expansion.SevenThree

end
