import Canon.Topology.Algebra.HuberRing.Sanity

open Filter Topology

namespace HuberRingSanity.PowerBoundedProbe

/-- `ℝ` is not a Huber ring, and `1/2` is a power-bounded element of `ℝ`. -/
theorem not_isHuberRing_real_and_isPowerBounded_half :
    ¬ IsHuberRing ℝ ∧ IsPowerBounded (1 / 2 : ℝ) :=
  ⟨not_isHuberRing_real,
    (isPowerBounded_real_iff _).mpr (abs_le.mpr ⟨by norm_num, by norm_num⟩)⟩

/-- The give-back, one instance: `ℚ_2` is a Huber ring, and its power-bounded elements are `ℤ_2`. -/
theorem isHuberRing_padic_two_and_powerBounded_eq :
    IsHuberRing ℚ_[2] ∧ powerBounded ℚ_[2] = (PadicInt.subring 2 : Set ℚ_[2]) :=
  ⟨isHuberRing_padic_two, powerBounded_padic⟩

end HuberRingSanity.PowerBoundedProbe
