import Canon.Topology.Knot.ColoredJones.Partition
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

namespace RescaleWidening

/-- The definition evaluated at the real space `ℝ`, `λ = 2`: `⟪3, 5⟫ = 2 · 15 = 30`.
See more: freed-quinn-finite-gauge-group, p. 21, prose.
Catalogue: qt-not-scalar-rescaling-of-a-hermitian-vector-space-e. -/
theorem rescale_two_real :
    ((InnerProductSpace.toCore : InnerProductSpace.Core ℝ ℝ).rescale 2 two_pos).inner 3 5 = 30 := by
  change (2 : ℝ) * ((5 : ℝ) * star (3 : ℝ)) = 30
  norm_num

/-- The source's standing assumption fails at this instance: the scalar field `ℝ` is not the
complex field of a hermitian space, for no real number squares to `-1`.
See more: freed-quinn-finite-gauge-group, p. 21, prose.
Catalogue: qt-not-scalar-rescaling-of-a-hermitian-vector-space-e. -/
theorem not_exists_sq_eq_neg_one : ¬ ∃ z : ℝ, z * z = -1 := by
  rintro ⟨z, hz⟩
  nlinarith [mul_self_nonneg z]

/-- The printed case given back: in the hermitian space `2·ℂ`, `⟪1, i⟫ = 2i`.
See more: freed-quinn-finite-gauge-group, p. 21, prose.
Catalogue: qt-not-scalar-rescaling-of-a-hermitian-vector-space-e. -/
theorem rescale_two_complex :
    ((InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).rescale 2 two_pos).inner 1
      Complex.I = 2 * Complex.I := by
  show ((2 : ℝ) : ℂ) * (Complex.I * star (1 : ℂ)) = 2 * Complex.I
  simp

end RescaleWidening

end
