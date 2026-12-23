/-
The path of the centre of the hole in the straightening.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Square

/-!
# The centre of the hole during the straightening

The straightening is given near the hole by segments, so at every time the centre of the hole
stays on the real axis and the derivative there turns no vector by a right angle or more.

## Main results

* `BordismPresentation.ModularFunctor.holeMotion_centre_im`.
* `BordismPresentation.ModularFunctor.inner_fderiv_holeMotion_centre_pos`.
-/

open Set Function Metric Filter
open scoped Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem holeCoord_zero_im : (holeCoord 0).im = 0 := by
  obtain ⟨t, ht, he⟩ := bandMap_zero_mem
  show Complex.arg (bandMap (0 / 2)) / (2 * Real.pi) = 0
  rw [zero_div, he, Complex.arg_ofReal_of_nonneg (bandRadius_pos.trans ht.1).le, zero_div]

theorem holeCoord_zero_mem : holeCoord 0 ∈ holeCoord '' closedBall 0 1 :=
  mem_image_of_mem _ (mem_closedBall_self zero_le_one)

/-- Near the centre of the hole the straightening runs along segments. -/
theorem exists_holeMotion_centre (t : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, holeMotion t =ᶠ[𝓝 (holeCoord 0)] holeSegment s := by
  obtain ⟨-, -, τ, hτ, h⟩ := exists_holeMotion.choose_spec
  exact ⟨τ t, hτ t, (h.filter_mono (nhds_le_nhdsSet holeCoord_zero_mem)).mono fun y hy => hy t⟩

/-- The centre of the hole stays on the real axis. -/
theorem holeMotion_centre_im (t : ℝ) : (holeMotion t (holeCoord 0)).im = 0 := by
  obtain ⟨s, -, h⟩ := exists_holeMotion_centre t
  rw [h.eq_of_nhds, holeSegment, holeParam_holeCoord (by simp)]
  simp [holeCoord_zero_im]

/-- At the centre of the hole the derivative of every stage turns no vector by a right angle. -/
theorem inner_fderiv_holeMotion_centre_pos (t : ℝ) {v : ℂ} (hv : v ≠ 0) :
    0 < ((fderiv ℝ (holeMotion t) (holeCoord 0)) v * starRingEnd ℂ v).re := by
  obtain ⟨s, hs, h⟩ := exists_holeMotion_centre t
  obtain ⟨hd, hp⟩ := inner_fderiv_holeSegment_pos hs (holeCoord_mem (w := 0) (by simp)) hv
  rwa [h.fderiv_eq, hd.fderiv]

/-- In particular the vertical vector keeps a positive imaginary part. -/
theorem im_fderiv_holeMotion_centre_I_pos (t : ℝ) :
    0 < ((fderiv ℝ (holeMotion t) (holeCoord 0)) Complex.I).im := by
  simpa using inner_fderiv_holeMotion_centre_pos t Complex.I_ne_zero

end BordismPresentation.ModularFunctor

end
