/-
The effective estimate of the sum and the twist of 7₇.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ShellCertificates
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSevenCore
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSevenFar
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels

/-!
# The sum and the twist of `7₇` from the level `320` on

The numbers over the region of the plane certificate meet the budget at the level `320`, so neither
the sum at `exp (2πi / N)` nor the twist at the saddle vanishes from there on.  The integral is
taken over the smaller ball; on the shell up to the cover the decay gives the gap.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenSeven.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SevenSeven.nonvanishingFrom`: the estimate.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenSeven (sumData saddleData saddleData_check)

namespace VolumeConjecture.ModularityAux.SevenSeven

/-- The numbers over the region. -/
def regionNumbers : RegionNumbers 4 7 where
  cert := planeCertificate
  budget :=
    { level := 320
      root := 17888544 / 1000000
      det := 11759 / 10000
      volume := 59822 / 1000000
      height := 50001 / 1000000
      flux := 2132 / 10000
      core := 8021 / 1000000
      outside := ⟨163259 / 10000, 3, (1305600000 - 1176000000) / 2 ^ 30⟩
      facets := ⟨84263 / 10000, 0, (1305600000 - 1208500000) / 2 ^ 30⟩
      plane := ⟨62780 / 10000, 0, (1305600000 - 1250000000) / 2 ^ 30⟩ }
  logSine := ![750 / 1000, 750 / 1000, 2000 / 1000, 1074 / 1000, 6932 / 10000, 6932 / 10000,
    1229 / 1000]
  edgeLogSine := ![243 / 100, 243 / 100, 243 / 100, 233 / 100, 233 / 100, 233 / 100, 233 / 100]
  centreLogSine := fun _ => 6932 / 10000
  edge := 4
  outerLevel := outerLevel
  edgeLevel := outerLevel
  centre := 152171 / 100000

/-- The numbers meet the budget. -/
theorem regionNumbers_check : RegionNumbers.check sumData regionNumbers = true := by
  decide +kernel

/-- The saddle lies in the boxes of the plane. -/
theorem saddleTest_planeCertificate : planeCertificate.plane.saddleTest saddleData = true := by
  decide +kernel

/-- The larger ball lies between the ellipsoid and the inner region. -/
theorem regionTest_shellCertificate :
    CoreCertificate.regionTest (D := sumData) shellCertificate sumData planeCertificate = true := by
  decide +kernel

/-- The decay reaches the gap of the levels on the shell. -/
theorem shellTest_planeCertificate :
    planeCertificate.shellTest shellCertificate.decay coreCertificate.radiusSq = true := by
  decide +kernel

/-- The core meets the budget. -/
theorem coreTest_coreCertificate :
    RegionNumbers.coreTest sumData regionNumbers coreCertificate saddleData = true := by
  decide +kernel

/-- **The sum and the twist of `7₇` from the level `320` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom sumData (saddleData.point u) 320 :=
  RegionNumbers.nonvanishing_of_shell (D := sumData) (X := regionNumbers) hu
    saddleData_check twist_rootPhase regionNumbers_check
    ⟨valid_planeCertificate, program_planeCertificate, outerCheck_planeCertificate,
      edgeCheck_planeCertificate, lineCheck_planeCertificate, segmentCheck_planeCertificate,
      farCheck_planeCertificate, valueCheck_planeCertificate⟩
    coreCertificate_check planeForm_check shellCertificate_check shellForm_check rfl
    saddleTest_planeCertificate regionTest_shellCertificate (by decide +kernel)
    shellTest_planeCertificate coreTest_coreCertificate

end VolumeConjecture.ModularityAux.SevenSeven

end
