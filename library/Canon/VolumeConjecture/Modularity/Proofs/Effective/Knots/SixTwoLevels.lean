/-
The estimate of the sum of 6₂ and of its twist at large levels, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixTwoCore
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SixTwo

/-!
# `6₂` from the level `420` on

The numbers over the region of the plane certificate, with those of the core, give that neither the
sum at `exp (2πi / N)` nor the twist at the saddle vanishes for `N ≥ 420`.

## Main definitions

* `VolumeConjecture.ModularityAux.SixTwo.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SixTwo.nonvanishingFrom`: the estimate.
-/

noncomputable section

open VolumeConjecture.Expansion.SixTwo (sumData saddleData saddleData_check)

namespace VolumeConjecture.ModularityAux.SixTwo

/-- The numbers over the region, with the budget at the level `420`. -/
def regionNumbers : RegionNumbers 3 5 where
  cert := planeCertificate
  budget :=
    { level := 420, root := (10247 / 500), det := (6563 / 5000), volume := (48352 / 500000)
      height := (52429 / 1048576), flux := (3417 / 10000), core := (2219 / 100000)
      outside := ⟨(87485 / 10000), 2, (60470 / 1000000)⟩
      facets := ⟨(92756 / 10000), 0, (60470 / 1000000)⟩
      plane := ⟨(71188 / 10000), 0, (38470 / 1000000)⟩ }
  logSine := ![(1733 / 2500), (1733 / 2500), (1733 / 2500), (40709 / 10000), (1733 / 2500)]
  edgeLogSine := ![(7427 / 2000), (7427 / 2000), (7427 / 2000), (40709 / 10000), (40709 / 10000)]
  centreLogSine := ![(1733 / 2500), (1733 / 2500), (1733 / 2500), (1733 / 2500), (1733 / 2500)]
  edge := 1
  outerLevel := planeCertificate.level
  edgeLevel := SixTwo.edgeLevel
  centre := (14963 / 10000)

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

/-- **Neither the sum of `6₂` at `exp (2πi / N)` nor its twist at the saddle vanishes from
`N = 420` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom sumData (saddleData.point u) 420 :=
  RegionNumbers.nonvanishing_of_certificates (D := sumData) (X := regionNumbers) hu
    saddleData_check isSplittable.rootPhase regionNumbers_check tested_regionNumbers
    coreCertificate_check planeForm_check saddleTest_planeCertificate regionTest_coreCertificate
    coreTest_regionNumbers

end VolumeConjecture.ModularityAux.SixTwo

end
