/-
The estimate of the sum of 7₆ and of its twist at large levels, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSixCore
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenSix

/-!
# `7₆` from the level `256` on

The numbers over the region of the plane certificate, with those of the core, give that neither the
sum at `exp (2πi / N)` nor the twist at the saddle vanishes for `N ≥ 256`.  At that level the
terms off the cubes, the facets and the rest of the plane come to about `0.28` in the units in which
the integral near the saddle is `0.294`.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenSix.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SevenSix.nonvanishingFrom`: the estimate.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenSix (sumData saddleData saddleData_check)

namespace VolumeConjecture.ModularityAux.SevenSix

/-- The numbers over the region, with the budget at the level `256`. -/
def regionNumbers : RegionNumbers 3 6 where
  cert := planeCertificate
  budget :=
    { level := 256, root := 16, det := (1111 / 1000), volume := (1969 / 25000)
      height := (52429 / 1048576), flux := (21 / 100), core := (1866 / 100000)
      outside := ⟨(697 / 100), 2, (93 / 1000)⟩
      facets := ⟨(843 / 100), 0, (93 / 1000)⟩
      plane := ⟨(119 / 25), 0, (19 / 400)⟩ }
  logSine := ![(347 / 500), (347 / 500), (347 / 500), (537 / 500), (347 / 500), (1227 / 1000)]
  edgeLogSine := ![(17 / 10), (17 / 10), (817 / 500), (817 / 500), (817 / 500), (817 / 500)]
  centreLogSine := fun _ => (347 / 500)
  edge := 8
  outerLevel := planeCertificate.level
  edgeLevel := SevenSix.edgeLevel
  centre := (417 / 250)

theorem regionNumbers_check : RegionNumbers.check (D := sumData) regionNumbers = true := by
  decide +kernel

theorem saddleTest_planeCertificate : planeCertificate.plane.saddleTest saddleData = true := by
  decide +kernel

theorem regionTest_coreCertificate :
    CoreCertificate.regionTest (D := sumData) coreCertificate sumData planeCertificate = true := by
  decide +kernel

theorem coreTest_regionNumbers :
    RegionNumbers.coreTest sumData regionNumbers coreCertificate saddleData = true := by
  decide +kernel

theorem tested_regionNumbers :
    RegionNumbers.Tested sumData regionNumbers program 3 where
  valid := valid_planeCertificate
  program := program_planeCertificate
  outer := outerCheck_planeCertificate
  edge := edgeCheck_planeCertificate
  line := lineCheck_planeCertificate
  segment := segmentCheck_planeCertificate
  far := farCheck_planeCertificate
  value := valueCheck_planeCertificate

/-- **Neither the sum of `7₆` at `exp (2πi / N)` nor its twist at the saddle vanishes from
`N = 256` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom sumData (saddleData.point u) 256 :=
  RegionNumbers.nonvanishing_of_certificates (D := sumData) (X := regionNumbers) hu
    saddleData_check isSplittable.rootPhase regionNumbers_check tested_regionNumbers
    coreCertificate_check planeForm_check saddleTest_planeCertificate regionTest_coreCertificate
    coreTest_regionNumbers

end VolumeConjecture.ModularityAux.SevenSix

end
