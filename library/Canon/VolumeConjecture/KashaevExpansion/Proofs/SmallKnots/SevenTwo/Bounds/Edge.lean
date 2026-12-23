import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Majorant

/-!
# An affine bound of the height left of the axis

At the height `B` the height right of the axis has a tangent; below it, reflected, lies every
height left of the axis.

## Main results

* `VolumeConjecture.Expansion.termHeight_neg_le_affine`
-/

open Complex Set
open scoped Real

namespace VolumeConjecture.Expansion

variable {c B lower slopeLo slopeHi : ℝ}

/-- An affine bound from the value and the slope at one height. -/
theorem termHeight_neg_le_affine (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) (hB : 0 ≤ B)
    (hlower : lower ≤ termHeight c B)
    (hlo : slopeLo ≤ arg (Complex.sin ((π * c : ℝ) + (π * B : ℝ) * I)))
    (hhi : arg (Complex.sin ((π * c : ℝ) + (π * B : ℝ) * I)) ≤ slopeHi) (b : ℝ) :
    termHeight (-c) b ≤ slopeHi * B - lower + (π - slopeLo) * |b| := by
  set f := arg (Complex.sin ((π * c : ℝ) + (π * B : ℝ) * I))
  have hconv := convexOn_termHeight (a := c) ⟨hc.1.le, hc.2.le⟩
  have hder : HasDerivAt (termHeight c) f B :=
    hasDerivAt_termHeight_snd hc.1 (by linarith [hc.2]) B
  have key : termHeight c B + f * (|b| - B) ≤ termHeight c |b| := by
    rcases lt_trichotomy |b| B with h | h | h
    · have h' := hconv.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h hder
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h'
      linarith
    · rw [h, sub_self, mul_zero, add_zero]
    · have h' := hconv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h hder
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h'
      linarith
  have e : termHeight c |b| = termHeight c b := by
    rcases abs_choice b with h | h <;> rw [h]
    exact termHeight_neg ⟨hc.1.le, by linarith [hc.2]⟩ b
  rw [termHeight_neg_left ⟨hc.1.le, hc.2⟩, ← e]
  have h1 := mul_le_mul_of_nonneg_right hhi hB
  have h2 := mul_le_mul_of_nonneg_right hlo (abs_nonneg b)
  linarith

end VolumeConjecture.Expansion
