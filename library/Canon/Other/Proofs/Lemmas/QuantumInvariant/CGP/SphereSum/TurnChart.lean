import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Basic

/-!
# The chart of the sphere at the pole of a sum

The change of chart in the collar extends over the centre to a positive chart of the three-sphere
about the pole at infinity: the inversion chart after the mirror in height.

## Main definitions

* `Canon.turnChart`: the chart.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

open ModifiedStrand (mirror)

/-- The chart of the sphere about the pole that is the change of chart in the collar off the
origin. -/
def turnChart (v : EuclideanSpace ℝ (Fin 3)) : SphereThree := inversionDisc 4 (mirror v)

lemma turnChart_zero : turnChart 0 = SphereThree.northPole := by
  rw [turnChart, map_zero, inversionDisc_zero]

/-- Off the origin the chart is the change of chart in the collar. -/
lemma turnChart_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    turnChart v = toSphereThree (sphereTurn v) := by
  rw [turnChart, inversionDisc_apply four_ne_zero ((map_ne_zero_iff _ mirror.injective).2 hv),
    norm_mirror, sphereTurn]

theorem turnChart_injective : Injective turnChart :=
  (inversionDisc_injective four_ne_zero).comp mirror.injective

theorem isLocalDiffeomorph_turnChart : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ turnChart := fun v =>
  (mirror.toDiffeomorph.isLocalDiffeomorph v).comp
    (hg := isLocalDiffeomorph_inversionDisc four_ne_zero (mirror v))

theorem isOrientationPreserving_turnChart :
    IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) turnChart := by
  intro v
  have hm : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ mirror v :=
    mirror.toDiffeomorph.isLocalDiffeomorph v
  refine PreservesOrientationAt.comp (o' := -standardOrientation 3) (g := inversionDisc 4)
    (f := mirror) ?_ ?_ ((isLocalDiffeomorph_inversionDisc four_ne_zero _).mdifferentiableAt
      (by simp)) (hm.mdifferentiableAt (by simp))
  · exact preservesOrientationAt_neg_left_iff.2
      (preservesOrientationAt_inversionDisc four_pos (mirror v))
  · refine (preservesOrientationAt_or_neg
      (bijective_differential hm (by simp))).resolve_left fun h => ?_
    have hdet := (preservesOrientation_self_iff_det_pos _ _).1 h
    rw [differential, mfderiv_eq_fderiv,
      show fderiv ℝ mirror v = _ from mirror.fderiv] at hdet
    linarith [ModifiedStrand.det_mirror, hdet]

end Canon

end
