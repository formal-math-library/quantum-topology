import Canon.Skein.Cluster.Ensemble.Duality

namespace LanglandsDualPrinted

open ClusterAlgebra

/-- The feed of type `B₂`: `ε = [[0,2],[-1,0]]`, `d = (1,2)`. -/
def feedB2 : Feed (Fin 2) := ⟨!![0, 2; -1, 0], ![1, 2], by decide, by decide⟩

/-- No feed on two vertices has the multipliers `(1, 1/2)`, the printed `d∨ = d⁻¹` of a feed with
`d = (1, 2)`: the multipliers of a feed are integers. -/
theorem not_exists_feed_d_eq_printed :
    ¬ ∃ j : Feed (Fin 2), ∀ a, ((j.d a : ℤ) : ℚ) = (((![1, 2] : Fin 2 → ℤ) a : ℤ) : ℚ)⁻¹ := by
  rintro ⟨j, hj⟩
  have h : ((j.d 1 : ℤ) : ℚ) = ((2 : ℤ) : ℚ)⁻¹ := hj 1
  have h2 : ((2 * j.d 1 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [h]
    norm_num
  have h3 : 2 * j.d 1 = 1 := Int.cast_injective h2
  omega

end LanglandsDualPrinted

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
