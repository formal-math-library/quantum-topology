import Canon.Topology.Knot.FiniteType.KnotAlgebra

namespace KnotAlgebraWideningExpansionParam

/-- At `a = i`: `y = π(i - 1) = -π + π i`, whose imaginary part is `π ≠ 0`, and `i` is not a real
number. The source's standing assumption (`a` real, near `1`) fails at this instance. -/
theorem expansionParam_I_and_I_not_real :
    VolumeConjecture.expansionParam Complex.I = -(Real.pi : ℂ) + Real.pi * Complex.I ∧
      (VolumeConjecture.expansionParam Complex.I).im = Real.pi ∧
      ¬ ∃ r : ℝ, (r : ℂ) = Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [VolumeConjecture.expansionParam]
    ring
  · simp [VolumeConjecture.expansionParam]
  · rintro ⟨r, hr⟩
    have h := congrArg Complex.im hr
    simp at h

/-- The printed case back: at the real point `a = 1`, `y = 0`. -/
theorem expansionParam_one : VolumeConjecture.expansionParam 1 = 0 := by
  simp [VolumeConjecture.expansionParam]

end KnotAlgebraWideningExpansionParam
