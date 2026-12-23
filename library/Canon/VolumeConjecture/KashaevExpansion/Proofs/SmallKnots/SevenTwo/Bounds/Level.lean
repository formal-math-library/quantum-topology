import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingVolumeBound
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Rate

/-!
# The height of the saddle of the double twist sum of `7₂`

`2π` times the real part of the rate at the saddle is the volume of the gluing, and a test of
integer bounds of Lobachevsky's function bounds that from below.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.le_re_potential_saddle`
-/

open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion.SevenTwo

/-- The test of the volume. -/
theorem gluingData_volumeTest : gluingData.volumeTest (2 * 569000000) = true := by
  decide +kernel

/-- **The height of the saddle** is at least `569000000 / 2 ^ 30`, about `0.5299`. -/
theorem le_re_potential_saddle {v : ℂ} (hv : saddleRoot.IsRoot v) :
    ((569000000 : ℤ) : ℝ) / 2 ^ 30 ≤ (sumData.potential (saddleData.point v)).re := by
  obtain ⟨u, hu⟩ := exists_isRoot
  obtain ⟨F, hF⟩ := exists_flattening hu
  obtain ⟨k, hk⟩ := exists_two_pi_I_mul_conj_rate hu hv (fun i => (hF i).2.2.1)
    (fun i => (hF i).2.2.2.1) fun i => (hF i).2.2.2.2
  have h := GluingData.two_pi_mul_re_rate gluingData_isValid hu orderTest
    (fun i => ⟨(hF i).1, (hF i).2.1⟩) hk
  have hb := GluingData.le_sum_blochWigner gluingData_isValid hu gluingData_volumeTest
  rw [← h, Complex.conj_re] at hb
  have hre : (sumData.rate (saddleData.point v)).re =
      (sumData.potential (saddleData.point v)).re := by
    simp [DilogData.rate]
  push_cast at hb ⊢
  nlinarith [Real.pi_pos]

end VolumeConjecture.Expansion.SevenTwo
