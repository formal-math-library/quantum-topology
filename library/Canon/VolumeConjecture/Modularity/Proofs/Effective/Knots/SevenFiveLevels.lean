/-
The estimate of the sum of 7₅ and of its twist at large levels, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenFiveCore
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenFive

/-!
# `7₅` from the level `256` on

The numbers over the region of the plane certificate, with those of the core, give that neither the
sum at `exp (2πi / N)` nor the twist at the saddle vanishes for `N ≥ 256`.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenFive.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SevenFive.nonvanishingFrom`: the estimate.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenFive (sumData saddleData saddleData_check)

namespace VolumeConjecture.ModularityAux.SevenFive

/-- The numbers over the region, with the budget at the level `256`. -/
def regionNumbers : RegionNumbers 3 5 where
  cert := planeCertificate
  budget :=
    { level := 256, root := (16000001 / 1000000), det := (2307 / 2000), volume := (46657 / 1000000)
      height := (52429 / 1048576), flux := (11 / 50), core := (716551 / 100000000)
      outside := ⟨(28217 / 5000), 1, (8021 / 100000)⟩
      facets := ⟨(29 / 5), 0, (8021 / 100000)⟩
      plane := ⟨(8449 / 2500), 0, (45211 / 1000000)⟩ }
  logSine := ![(6131 / 5000), (201 / 200), (1733 / 2500), (30143 / 10000), (12281 / 5000)]
  edgeLogSine := ![(30143 / 10000), (30143 / 10000), (16511 / 5000), (30143 / 10000),
      (16511 / 5000)]
  centreLogSine := ![(1733 / 2500), (1733 / 2500), (1733 / 2500), (1733 / 2500), (1733 / 2500)]
  edge := 2
  outerLevel := planeCertificate.level
  edgeLevel := SevenFive.edgeLevel
  centre := (527 / 625)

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

/-- **Neither the sum of `7₅` at `exp (2πi / N)` nor its twist at the saddle vanishes from
`N = 256` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom sumData (saddleData.point u) 256 :=
  RegionNumbers.nonvanishing_of_certificates (D := sumData) (X := regionNumbers) hu
    saddleData_check isSplittable.rootPhase regionNumbers_check tested_regionNumbers
    coreCertificate_check planeForm_check saddleTest_planeCertificate regionTest_coreCertificate
    coreTest_regionNumbers

end VolumeConjecture.ModularityAux.SevenFive

end
