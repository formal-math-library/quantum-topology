/-
The estimate of the sum of 7₃ and of its twist at large levels, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenThreeCore
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenThreeReduced

/-!
# `7₃` from the level `352` on

The numbers over the region of the plane certificate, with those of the core, give that neither the
sum in three indices at `exp (2πi / N)` nor its twist at the saddle vanishes for `N ≥ 352`, and so
the same for the sum of `7₃`.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenThree.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SevenThree.nonvanishingFrom`: the estimate.
-/

noncomputable section

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SevenThree

/-- The numbers over the region, with the budget at the level `352`. -/
def regionNumbers : RegionNumbers 3 5 where
  cert := planeCertificate
  budget :=
    { level := 352, root := (187617 / 10000), det := (13697 / 10000), volume := (8549 / 100000)
      height := (52429 / 1048576), flux := (5953 / 10000), core := (11466 / 1000000)
      outside := ⟨(541 / 100), 1, (6735 / 100000)⟩
      facets := ⟨(7395 / 1000), 0, (6735 / 100000)⟩
      plane := ⟨(49 / 10), 0, (3835 / 100000)⟩ }
  logSine := ![(6932 / 10000), (303 / 100), (73 / 100), (75 / 100), (6932 / 10000)]
  edgeLogSine := ![(3015 / 1000), (3015 / 1000), (3015 / 1000), (323 / 100), (323 / 100)]
  centreLogSine :=
    ![(6932 / 10000), (6932 / 10000), (6932 / 10000), (6932 / 10000), (6932 / 10000)]
  edge := 2
  outerLevel := planeCertificate.level
  edgeLevel := SevenThree.edgeLevel
  centre := (7745 / 10000)

theorem hasRootPhase_reducedData : HasRootPhase reducedData := fun k => by
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self (k 0 - 1)
  have hs' : ((k 0 : ℚ) - 1) * (k 0 - 1 + 1) = s + s := mod_cast hs
  constructor
  · rw [powerExponent]
    have h : ∑ i, ∑ j, reducedData.quad i j * k i * k j + ∑ i, reducedData.lin i * k i =
        ((s - k 0 * k 1 - k 1 * k 1 + k 1 * k 2 - k 1 + k 2 : ℤ) : ℚ) := by
      simp [reducedData, Fin.sum_univ_three]
      linear_combination (1 / 2 : ℚ) * hs'
    rw [h, Int.floor_intCast]
  · rw [signExponent]
    have h : 2 * ∑ i, reducedData.linN i * k i = ((k 0 + 2 * k 1 - 2 * k 2 : ℤ) : ℚ) := by
      simp [reducedData, Fin.sum_univ_three]
      ring
    rw [h, Int.floor_intCast]

theorem regionNumbers_check : RegionNumbers.check (D := reducedData) regionNumbers = true := by
  decide +kernel

theorem saddleTest_planeCertificate : planeCertificate.plane.saddleTest reducedSaddle = true := by
  decide +kernel

theorem regionTest_coreCertificate :
    CoreCertificate.regionTest (D := reducedData) coreCertificate reducedData planeCertificate =
      true := by
  decide +kernel

theorem coreTest_regionNumbers :
    RegionNumbers.coreTest reducedData regionNumbers coreCertificate reducedSaddle = true := by
  decide +kernel

theorem tested_regionNumbers :
    RegionNumbers.Tested reducedData regionNumbers program 3 where
  valid := valid_planeCertificate
  program := program_planeCertificate
  outer := outerCheck_planeCertificate
  edge := edgeCheck_planeCertificate
  line := lineCheck_planeCertificate
  segment := segmentCheck_planeCertificate
  far := farCheck_planeCertificate
  value := valueCheck_planeCertificate

/-- **Neither the sum of `7₃` at `exp (2πi / N)` nor its twist at the saddle vanishes from
`N = 352` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : Expansion.SevenThree.saddleData.root.IsRoot u) :
    NonvanishingFrom Expansion.SevenThree.sumData (Expansion.SevenThree.saddleData.point u) 352 :=
  nonvanishingFrom_of_reduced hu (by norm_num)
    (RegionNumbers.nonvanishing_of_certificates (D := reducedData) (X := regionNumbers)
      (S := reducedSaddle) hu reducedSaddle_check hasRootPhase_reducedData regionNumbers_check
      tested_regionNumbers coreCertificate_check planeForm_check saddleTest_planeCertificate
      regionTest_coreCertificate coreTest_regionNumbers)

end VolumeConjecture.ModularityAux.SevenThree

end
