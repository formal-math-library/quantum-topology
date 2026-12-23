/-
The effective estimate of the sum and the twist of 6₁.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixOneCore
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels

/-!
# The sum and the twist of `6₁` from the level `256` on

The numbers over the region of the plane certificate meet the budget at the level `256`, so neither
the sum at `exp (2πi / N)` nor the twist at the saddle vanishes from there on.

## Main definitions

* `VolumeConjecture.ModularityAux.SixOne.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SixOne.nonvanishingFrom`: the estimate.
-/

noncomputable section

namespace VolumeConjecture.ModularityAux.SixOne

/-- The numbers over the region. -/
def regionNumbers : RegionNumbers 2 3 where
  cert := planeCertificate
  budget :=
    { level := 256
      root := 16
      det := 1355 / 1000
      volume := 337 / 1000
      height := 501 / 10000
      flux := 56 / 100
      core := 59 / 1000
      outside := ⟨11, 1, 975 / 10000⟩
      facets := ⟨109 / 10, 0, 975 / 10000⟩
      plane := ⟨72 / 10, 0, 554 / 10000⟩ }
  logSine := ![141 / 100, 233 / 100, 281 / 100]
  edgeLogSine := ![233 / 100, 233 / 100, 246 / 100]
  centreLogSine := ![694 / 1000, 694 / 1000, 694 / 1000]
  edge := 4
  outerLevel := planeCertificate.level
  edgeLevel := edgeLevel
  centre := 132 / 100

/-- The numbers meet the budget. -/
theorem regionNumbers_check : RegionNumbers.check sixOneData regionNumbers = true := by
  decide +kernel

/-- The saddle lies in the boxes of the plane. -/
theorem saddleTest_planeCertificate : planeCertificate.plane.saddleTest saddleData = true := by
  decide +kernel

/-- The core lies between the ellipsoid and the inner region. -/
theorem regionTest_coreCertificate :
    CoreCertificate.regionTest (D := sixOneData) coreCertificate sixOneData planeCertificate =
      true := by
  decide +kernel

/-- The core meets the budget. -/
theorem coreTest_coreCertificate :
    RegionNumbers.coreTest sixOneData regionNumbers coreCertificate saddleData = true := by
  decide +kernel

/-- **The sum and the twist of `6₁` from the level `256` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom sixOneData (saddleData.point u) 256 :=
  RegionNumbers.nonvanishing_of_certificates (D := sixOneData) (X := regionNumbers) hu
    saddleData_check
    hasRootPhase_sixOne regionNumbers_check
    ⟨valid_planeCertificate, rfl, outerCheck_planeCertificate, edgeCheck_planeCertificate,
      lineCheck_planeCertificate, segmentCheck_planeCertificate, farCheck_planeCertificate,
      valueCheck_planeCertificate⟩
    coreCertificate_check planeForm_check saddleTest_planeCertificate regionTest_coreCertificate
    coreTest_coreCertificate

end VolumeConjecture.ModularityAux.SixOne

end
