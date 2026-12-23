import Canon.Topology.Algebra.HuberRing.Sanity

open Filter Topology

namespace HuberRingSanity.PseudoUniformizerProbe

/-- `ℝ` is not a Huber ring, and `1/2` is a pseudo-uniformizer of `ℝ`. -/
theorem not_isHuberRing_real_and_isPseudoUniformizer_half :
    ¬ IsHuberRing ℝ ∧ IsPseudoUniformizer (1 / 2 : ℝ) :=
  ⟨not_isHuberRing_real, isUnit_iff_ne_zero.mpr (by norm_num),
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩

/-- The give-back, one instance: `ℚ_2` is a Tate ring, so a Huber ring, and `2` is a
pseudo-uniformizer of it. -/
theorem isTateRing_padic_two_and_isPseudoUniformizer_two :
    IsTateRing ℚ_[2] ∧ IsPseudoUniformizer ((2 : ℕ) : ℚ_[2]) :=
  ⟨isTateRing_padic_two, isPseudoUniformizer_p_padic (p := 2)⟩

end HuberRingSanity.PseudoUniformizerProbe
