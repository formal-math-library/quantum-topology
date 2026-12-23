/-
The estimate of the sum of 7₄ and of its twist at large levels, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenFourCore
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenFour

/-!
# `7₄` from the level `256` on

The numbers over the region of the plane certificate, with those of the core, give that neither the
sum at `exp (2πi / N)` nor the twist at the saddle vanishes for `N ≥ 256`.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenFour.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SevenFour.nonvanishingFrom`: the estimate.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenFour (sumData saddleData saddleData_check)

namespace VolumeConjecture.ModularityAux.SevenFour

/-- The numbers over the region, with the budget at the level `256`. -/
def regionNumbers : RegionNumbers 3 5 where
  cert := planeCertificate
  budget :=
    { level := 256, root := 16, det := (15357 / 10000), volume := (23335 / 100000)
      height := (14 / 100), flux := (6562 / 10000), core := (7692 / 1000000)
      outside := ⟨(10482 / 1000), 2, (11135 / 100000)⟩
      facets := ⟨(9882 / 1000), 0, (11135 / 100000)⟩
      plane := ⟨(7483 / 1000), 0, (66156 / 1000000)⟩ }
  logSine := ![(73 / 100), (194 / 100), (246 / 100), (194 / 100), (246 / 100)]
  edgeLogSine := ![(233 / 100), (233 / 100), (246 / 100), (233 / 100), (246 / 100)]
  centreLogSine := ![(70 / 100), (70 / 100), (70 / 100), (70 / 100), (70 / 100)]
  edge := 4
  outerLevel := planeCertificate.level
  edgeLevel := planeCertificate.level
  centre := (9748 / 10000)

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

/-- **Neither the sum of `7₄` at `exp (2πi / N)` nor its twist at the saddle vanishes from
`N = 256` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom sumData (saddleData.point u) 256 :=
  RegionNumbers.nonvanishing_of_certificates (D := sumData) (X := regionNumbers) hu
    saddleData_check isSplittable.rootPhase regionNumbers_check tested_regionNumbers
    coreCertificate_check planeForm_check saddleTest_planeCertificate regionTest_coreCertificate
    coreTest_regionNumbers

end VolumeConjecture.ModularityAux.SevenFour

end
