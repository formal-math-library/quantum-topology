/-
The levels of the potential of the sum of 6₁, checked in integers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneCertificate
import Canon.VolumeConjecture.Modularity.Proofs.SixOneData

/-!
# The plane certificate of `6₁`

The levels that the criterion of non-vanishing asks of the double sum of `6₁` from the level `256`
on: `0.0975` below the value at the saddle on the torus off the inner region, on the lines and on
the segments over the shell, `0.105` nearer than `4 / 256` to the ends, and `0.055` on the plane off
the ellipsoid of radius `0.4`.

## Main definitions

* `VolumeConjecture.ModularityAux.SixOne.planeCertificate`: the data.

## Main results

* `VolumeConjecture.ModularityAux.SixOne.valid_planeCertificate` and the other tests.
-/

noncomputable section

namespace VolumeConjecture.ModularityAux.SixOne

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle, and the norm, the upper
triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 2 where
  plane :=
    { slant := ![![896, -480], ![-352, -3504]]
      saddleRe := [(109213, 109216), (70303, 70307)]
      saddleIm := [(-97362, -97350), (60456, 60468)] }
  region := [(144, 246), (4, 220)]
  argRegion := [(144, 246), (4, 220), (3, 220)]
  height := 52429
  level := 433110000
  planeLevel := 478200000
  saddleLevel := 537800000
  norm := [[(257, 0), (0, 18)], [(0, 0), (238, 0)]]
  radius := 410

/-- The level nearer than `4 / 256` to the ends, in units of `2⁻³⁰`. -/
def edgeLevel : ℕ := 425050000

/-- The boxes and the constants are as the proofs need. -/
theorem valid_planeCertificate : planeCertificate.valid sixOneData = true := by decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 2 (planeCertificate.program sixOneData) planeCertificate.innerRegion
      (planeCertificate.innerArgRegion sixOneData) planeCertificate.level = true := by
  decide +kernel

/-- The real values near the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 2 (planeCertificate.program sixOneData) (List.replicate 2 (4, 256))
      (List.replicate 3 (4, 252)) edgeLevel = true := by
  decide +kernel

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck sixOneData (planeCertificate.program sixOneData) = true := by
  decide +kernel

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck sixOneData = true := by
  decide +kernel

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck (planeCertificate.program sixOneData) = true := by
  decide +kernel

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck sixOneData 3 = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SixOne

end
