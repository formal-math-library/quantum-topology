import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Bounds

/-!
# The expansion of the reduced sum of `6₃`

The sum over the range of the data grows like `exp (N V) N ^ (3 / 2)`, `V` the rate at the
saddle, with an expansion to all orders whose leading coefficient is not zero.

## Main results

* `VolumeConjecture.Expansion.SixThree.exists_hasExpansion_sum`
-/

noncomputable section

namespace VolumeConjecture.Expansion.SixThree

variable {u : ℂ}

/-- The expansion of the reduced sum at the saddle. -/
theorem exists_hasExpansion_sum (hu : saddleRoot.IsRoot u) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ =>
      (∑ k ∈ sumData.indices N, sumData.summand N k) /
        (Complex.exp (N * sumData.rate (saddleData.point u)) *
          ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a := by
  have hσ : sumData.signSum = 0 := by
    show ∑ j : Fin 6, _ = _
    simp [sumData, Fin.sum_univ_six]
  obtain ⟨a, ha, h⟩ := DilogData.exists_hasExpansion sumData (saddleBounds hu) (by simp [hσ])
  have e : complexPoint (saddleRe u) (saddleIm u) = saddleData.point u := by
    funext i
    simp [saddleRe, saddleIm, Complex.re_add_im]
  exact ⟨a, ha, e ▸ h⟩

end VolumeConjecture.Expansion.SixThree

end
