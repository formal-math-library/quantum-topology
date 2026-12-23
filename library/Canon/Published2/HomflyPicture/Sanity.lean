import Canon.Homfly.BallSkein.Sanity
import Canon.Homfly.ClosedSkein
import Canon.Published2.HomflyPicture

/-!
# Tests for the pictures of the framed Homfly skein relations

Links that show the pictures satisfy the skein relations. Some framed points tell the pictures from
each other, from the other smoothing of a crossing and from the curl of the other sign.
-/

namespace Published2.HomflyPictureTests

open Homfly HomflyPicture Knot.BallCurve AxisStrands
open scoped Topology

/-- The pictures are those in the library's definition of the skeins. -/
theorem eq_library_pictures :
    HomflyPicture.positiveCrossing = Homfly.positiveCrossing ∧
      HomflyPicture.negativeCrossing = Homfly.negativeCrossing ∧
        smoothing = orientedSmoothing ∧ curl = twistedStrand :=
  ⟨rfl, rfl, rfl, rfl⟩

section Relations

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {F : Set ℂ}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Three links over a plane surface that show the two crossings and their smoothing in one cube and
are equal elsewhere satisfy the relation `x⁻¹ L₊ - x L₋ = z L₀` in the skein. -/
theorem crossing_relation {Tp Tm Tz : ClosedLink F} (hφ : IsChartIn (thickening F) φ)
    (hp : ShowsPicture φ HomflyPicture.positiveCrossing Tp)
    (hm : ShowsPicture φ HomflyPicture.negativeCrossing Tm) (hz : ShowsPicture φ smoothing Tz)
    (hpm : AgreeOff φ Tp Tm) (hpz : AgreeOff φ Tp Tz) :
    (↑x⁻¹ : R) • ClosedSkein.mk x v z Tp - (x : R) • ClosedSkein.mk x v z Tm =
      z • ClosedSkein.mk x v z Tz := by
  refine sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inl
    ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ?_⟩))))
  simp [Finsupp.smul_single]

/-- A link over a plane surface that shows a positive curl where another one, equal elsewhere, shows
a strand without curls is `x v⁻¹` times that link in the skein. -/
theorem curl_relation {T T' : ClosedLink F} (hφ : IsChartIn (thickening F) φ)
    (h1 : ShowsPicture φ (curl 1) T) (h0 : ShowsPicture φ (curl 0) T') (h : AgreeOff φ T T') :
    ClosedSkein.mk x v z T = ((x : R) * ↑v⁻¹) • ClosedSkein.mk x v z T' := by
  refine sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inr
    ⟨φ, T, T', hφ, h1, h0, h, ?_⟩))))
  simp [Finsupp.smul_single]

end Relations

/-- Over the origin the upper strand of the positive crossing runs along the first axis and the
lower one along the second axis. The negative crossing has no such upper strand. -/
theorem positiveCrossing_over :
    (vec 0 0 1, vec 1 0 0, vertical) ∈ HomflyPicture.positiveCrossing ∧
      (vec 0 0 (-1), vec 0 1 0, vertical) ∈ HomflyPicture.positiveCrossing ∧
        (vec 0 0 1, vec 1 0 0, vertical) ∉ HomflyPicture.negativeCrossing :=
  BallSkeinSanity.positiveCrossing_over

/-- The smoothing lies in the plane and passes through the points where the two strands of the
crossing go out. -/
theorem smoothing_flat :
    (∀ q ∈ smoothing, q.1 2 = 0) ∧ (∃ q ∈ smoothing, q.1 = vec 2 0 0) ∧
      ∃ q ∈ smoothing, q.1 = vec 0 2 0 := by
  refine ⟨?_, BallSkeinSanity.orientedSmoothing_arcs⟩
  rintro q (⟨t, -, a, e, b, -, -, rfl⟩ | ⟨t, -, a, e, b, -, -, rfl⟩) <;> simp [smoothingArc]

/-- Each arc of the smoothing stays on its side of the crossing: it turns from the incoming end of
one strand to the outgoing end of the other one, in whose direction it runs there. -/
theorem smoothing_turns :
    (∀ q ∈ smoothing, q.1 0 * q.1 1 ≤ 0) ∧
      ∀ q ∈ smoothing, q.1 = vec 2 0 0 → 0 < q.2.1 0 ∧ q.2.1 1 = 0 := by
  constructor
  · rintro q (⟨t, -, a, e, b, -, -, rfl⟩ | ⟨t, -, a, e, b, -, -, rfl⟩) <;>
      have h := sq_le_sq.2 ((Skein.abs_le_smoothAbs t).trans (le_abs_self _)) <;>
      simp [smoothingArc] <;> nlinarith
  · have he : smoothingArc (-1) =ᶠ[𝓝 2] fun u => vec u 0 0 := by
      filter_upwards [eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num)] with u hu
      have hu' : |u| = u := abs_of_pos (by linarith)
      simp [smoothingArc, Skein.smoothAbs_eq_abs_of_le (hu'.symm ▸ hu.le), hu', toLp_eq_vec]
    have hd : deriv (smoothingArc (-1)) 2 = vec 1 0 0 := he.deriv_eq.trans
      (hasDerivAt_vec (hasDerivAt_id 2) (hasDerivAt_const 2 0) (hasDerivAt_const 2 0)).deriv
    rintro q (⟨t, -, a, e, b, ha, -, rfl⟩ | ⟨t, -, a, e, b, ha, -, rfl⟩) h
    · rw [smoothingArc_eq, vec_eq_iff] at h
      linarith [le_abs_self t, Skein.abs_le_smoothAbs t]
    · rw [smoothingArc_eq, vec_eq_iff] at h
      obtain rfl : t = 2 := by linarith
      simp [hd, ha]

/-- A strand with a curl is not the strand without curls. -/
theorem curl_one_ne_curl_zero : curl 1 ≠ curl 0 :=
  BallSkeinSanity.twistedStrand_ne

/-- The framing of a positive curl turns like a right-handed screw: on the way along the first axis
it leaves the vertical towards the negative second axis.  That of a negative curl turns the other
way. -/
theorem curl_turns :
    (∀ q ∈ curl 1, q.1 = vec (-1 / 2) 0 0 → q.2.2 1 < 0) ∧
      ∀ q ∈ curl (-1), q.1 = vec (-1 / 2) 0 0 → 0 < q.2.2 1 := by
  have hd (t : ℝ) : deriv (fun s : ℝ => vec s 0 0) t = vec 1 0 0 :=
    (hasDerivAt_vec (hasDerivAt_id t) (hasDerivAt_const t 0) (hasDerivAt_const t 0)).deriv
  have h1 := BallSkeinSanity.twistFrame_right_handed
  constructor
  · rintro q ⟨t, -, a, e, b, -, he, rfl⟩ h
    obtain rfl : t = -1 / 2 := ((vec_eq_iff ..).1 ((toLp_eq_vec ..).symm.trans h)).1
    simpa [hd, toLp_eq_vec] using mul_neg_of_pos_of_neg he h1
  · rintro q ⟨t, -, a, e, b, -, he, rfl⟩ h
    obtain rfl : t = -1 / 2 := ((vec_eq_iff ..).1 ((toLp_eq_vec ..).symm.trans h)).1
    simpa [hd, toLp_eq_vec] using mul_pos he (by simpa [twistFrame] using h1 :
      0 < twistFrame (-1) (-1 / 2) 1)

end Published2.HomflyPictureTests
