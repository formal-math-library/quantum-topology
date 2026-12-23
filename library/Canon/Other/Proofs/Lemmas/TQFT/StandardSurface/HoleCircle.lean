import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleRing
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnDiffeo
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding

/-!
# The inner circle of the ring round a hole

The circle of radius `5 / 4` of the upper sheet round a hole is a parallel of the ring round it,
so its flat lift is isotopic to that of the middle circle. The embedding of the surface without
its point furthest to the left carries the circle of the first hole to that of the second, and a
half turn of the holes after the first carries that to the circle of the last of them.

## Main results

* `Canon.StandardSurface.range_parallel_holeRing`: the points of the circle;
* `Canon.IsAnnularBand.isIsotopic_flatLift_parallel`: parallels have isotopic flat lifts;
* `Canon.StandardSurface.sideEmbedding_holeRing`, `Canon.StandardSurface.holesTurnDiffeo_holeRing`:
  the images of the circle.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- The parallels of a band have isotopic flat lifts. -/
theorem IsAnnularBand.isIsotopic_flatLift_parallel {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (a b : ℝ) :
    (he.parallel a).flatLift.IsIsotopic (he.parallel b).flatLift := by
  have hc : ContDiff ℝ ∞ fun s : ℝ => (1 - s) * a + s * b := by fun_prop
  refine SimpleClosedCurve.IsIsotopic.flatLift
    ⟨fun s => he.parallel ((1 - s) * a + s * b),
      he.contMDiff.comp (contMDiff_snd.prodMk_space (hc.contMDiff.comp contMDiff_fst)), ?_, ?_⟩
  · simp
  · simp

namespace StandardSurface

open HandlebodyProfile RegularFunction QuantumRep

variable {g k : ℕ}

/-- The squared radius of the circle. -/
theorem sqDist_ringPlane_inner (k : ℕ) (t : ℝ) :
    sqDist k (k + 1) (ringPlane k (t, -(1 / 2))) = innerRadius k (k + 1) ^ 2 := by
  have hc : centreBetween k (k + 1) = holeAbscissa k := by
    simp [centreBetween, holeAbscissa]; ring
  rw [sqDist, hc, sq_ringPlane, show innerRadius k (k + 1) = 5 / 4 by
    simp [innerRadius, hc, holeAbscissa]; ring, show ringRadius (-(1 / 2)) = 5 / 4 from
    ringRadius_half.2]

/-- The points of the circle. -/
theorem range_parallel_holeRing (hk : k < g) :
    ((isAnnularBand_holeRing hk).parallel (-(1 / 2))).range =
      {p | 0 < incl p 2 ∧ sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 < incl (holeRing g k (t, -(1 / 2))) 2
      rw [incl_holeRing hk]
      simpa using profile_ringPlane_pos hk _
    · show sqDist k (k + 1) (plane (holeRing g k (t, -(1 / 2)))) = _
      rw [plane_holeRing hk, sqDist_ringPlane_inner]
  · obtain ⟨hz, hd⟩ := hp
    have hc : centreBetween k (k + 1) = holeAbscissa k := by
      simp [centreBetween, holeAbscissa]; ring
    rw [sqDist, hc, show innerRadius k (k + 1) = 5 / 4 by
      simp [innerRadius, hc, holeAbscissa]; ring] at hd
    set z : ℂ := ⟨(holeAbscissa k - (plane p).1) / (5 / 4), -(plane p).2 / (5 / 4)⟩
    have hz1 : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      simp only [z]
      field_simp
      linear_combination 16 * hd
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    show holeRing g k (z.arg / (2 * Real.pi), -(1 / 2)) = p
    rw [holeRing, show ringPlane k (z.arg / (2 * Real.pi), -(1 / 2)) = plane p from ?_]
    · exact lift_plane (by simp [sign, hz.le])
    have e0 := Complex.norm_mul_cos_arg z
    have e1 := Complex.norm_mul_sin_arg z
    rw [hz1, one_mul] at e0 e1
    simp only [ringPlane, show ringRadius (-(1 / 2)) = 5 / 4 from ringRadius_half.2,
      show 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg by field_simp, e0, e1, z]
    ext <;> simp <;> ring

/-- The embedding carries the circle round the first hole to that round the second. -/
theorem sideEmbedding_holeRing (hg : 0 < g) (t : ℝ)
    (p : puncturedOpens ({base g} : Finset (Surface g)))
    (hp : p.1 = holeRing g 0 (t, -(1 / 2))) :
    sideEmbedding g p = holeRing (g + 1) 1 (t, -(1 / 2)) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hd := sq_ringPlane 0 (t, -(1 / 2))
  simp only [show holeAbscissa 0 = 3 by simp [holeAbscissa],
    show ringRadius (-(1 / 2)) = 5 / 4 from ringRadius_half.2] at hd
  have h0 : incl p.1 0 = (ringPlane 0 (t, -(1 / 2))).1 := by simp [hp, incl_holeRing hg]
  have h1 : incl p.1 1 = (ringPlane 0 (t, -(1 / 2))).2 := by simp [hp, incl_holeRing hg]
  have hx : 153 / 100 ≤ incl p.1 0 := by
    rw [h0]
    nlinarith [sq_nonneg (ringPlane 0 (t, -(1 / 2))).2]
  have he := incl_sideEmbedding_of_le hg p (by rw [h0, h1]; nlinarith) hx
  rw [holeRing, show ringPlane 1 (t, -(1 / 2)) = plane (sideEmbedding g p) from ?_,
    lift_plane (show 0 ≤ sign true * incl (sideEmbedding g p) 2 from ?_)]
  · simp [he, hp, incl_holeRing hg, sign]
  · ext <;> simp [plane, he, h0, h1, ringPlane, holeAbscissa]
    ring

/-- The half turn of the holes after the first carries the circle round the second hole to that
round the last of them. -/
theorem holesTurnDiffeo_holeRing {i : ℕ} (hi : i + 2 ≤ g) (t : ℝ) :
    holesTurnDiffeo g (show 1 < i + 2 by omega) hi 1 (holeRing g 1 (t, -(1 / 2))) =
      holeRing g (i + 1) (t + 1 / 2, -(1 / 2)) := by
  have h1 : 1 < g := by omega
  have hr : ringRadius (-(1 / 2)) = 5 / 4 := ringRadius_half.2
  have hd : sqDist 1 (i + 2) (ringPlane 1 (t, -(1 / 2))) ≤ holesInner 1 (i + 2) ^ 2 := by
    simp only [sqDist, holesInner, centreBetween, ringPlane, holeAbscissa, hr]
    push_cast
    nlinarith [Real.cos_le_one (2 * Real.pi * t), Real.neg_one_le_cos (2 * Real.pi * t),
      Real.sin_sq_add_cos_sq (2 * Real.pi * t), (i : ℕ).cast_nonneg (α := ℝ)]
  set P := holesTurnDiffeo g (show 1 < i + 2 by omega) hi 1 (holeRing g 1 (t, -(1 / 2)))
  have he : incl P = _ := incl_holesTurnDiffeo _ hi 1 _
  rw [plane_holeRing h1, holesTurn_of_le (by omega) hd] at he
  rw [holeRing, show ringPlane (i + 1) (t + 1 / 2, -(1 / 2)) = plane P from ?_,
    lift_plane (show 0 ≤ sign true * incl P 2 from ?_)]
  · simp [he, incl_holeRing h1, sign]
  · simp only [plane, he, ringPlane, centreBetween, holeAbscissa,
      show 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi]
    ext <;> simp
    ring

end StandardSurface

end Canon

end
