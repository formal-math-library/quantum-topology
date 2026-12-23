/-
The estimate of the sum of 6₃ and of its twist at large levels, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ShellLevel
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixThreeCore
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SixThree

/-!
# `6₃` from the level `400` on

The numbers over the region of the plane certificate, with those of the two cores, give that
neither the sum at `exp (2πi / N)` nor the twist at the saddle vanishes for `N ≥ 400`.  The
integral is taken over the smaller core; on the shell between the two the decay gives the gap on
the plane.

## Main definitions

* `VolumeConjecture.ModularityAux.SixThree.regionNumbers`: the numbers.

## Main results

* `VolumeConjecture.ModularityAux.SixThree.nonvanishingFrom`: the estimate.
-/

noncomputable section

open Complex Set VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux.SixThree

open Expansion.SixThree (sumData saddleData saddleData_check)

/-- The numbers over the region, with the budget at the level `400`. -/
def regionNumbers : RegionNumbers 3 6 where
  cert := planeCertificate
  budget :=
    { level := 400, root := 20, det := (667 / 625), volume := (23559 / 1000000)
      height := (31457 / 1048576), flux := (967 / 5000), core := (11 / 1250)
      outside := ⟨(52472 / 10000), 1, (53295 / 1000000)⟩
      facets := ⟨(53 / 10), 0, (53295 / 1000000)⟩
      plane := ⟨(1933 / 500), 0, (28319 / 1000000)⟩ }
  logSine := ![(1313 / 1000), (327 / 200), (1313 / 1000), (6933 / 10000), (8187 / 2000),
      (6933 / 10000)]
  edgeLogSine := ![(6029 / 2000), (6029 / 2000), (6029 / 2000), (6029 / 2000), (3189 / 1000),
      (3189 / 1000)]
  centreLogSine := ![(6933 / 10000), (6933 / 10000), (6933 / 10000), (6933 / 10000),
      (6933 / 10000), (6933 / 10000)]
  edge := 2
  outerLevel := planeCertificate.level
  edgeLevel := SixThree.edgeLevel
  centre := (7395 / 10000)

theorem regionNumbers_check : RegionNumbers.check (D := sumData) regionNumbers = true := by
  decide +kernel

theorem saddleTest_planeCertificate : planeCertificate.plane.saddleTest saddleData = true := by
  decide +kernel

theorem regionTest_shellCore :
    CoreCertificate.regionTest (D := sumData) shellCore sumData planeCertificate = true := by
  decide +kernel

theorem coreTest_regionNumbers :
    RegionNumbers.coreTest sumData regionNumbers coreCertificate saddleData = true := by
  decide +kernel

theorem shellTest_planeCertificate :
    planeCertificate.shellTest shellCore.decay coreCertificate.radiusSq = true := by
  decide +kernel

/-- Both levels on the torus. -/
theorem realValue_le {x : Fin 3 → ℝ} (hx : x ∈ Icc (0 : Fin 3 → ℝ) 1) :
    (x ∉ planeCertificate.innerSet sumData →
      sumData.realValue x ≤ planeCertificate.level / 2 ^ 30) ∧
    (x ∉ boxSet sumData (List.replicate 3 (2, 256)) (List.replicate 6 (2, 254)) →
      sumData.realValue x ≤ edgeLevel / 2 ^ 30) := by
  have key := fun (y : Fin 3 → ℝ) (hy : y ∈ Icc (0 : Fin 3 → ℝ) 1) =>
    PlaneCertificate.realValue_le_of_levelsTest valid_shearCertificate
      program_shearCertificate rfl rfl
      (by decide +kernel : edgeLevel ≤ planeCertificate.level) levelsTest_shearCertificate hy
  refine ⟨fun hx' => ?_, fun hx' => ?_⟩
  · refine realValue_le_of_shear (I₀ := (12, 85)) (I₁ := (9, 69)) (I₂ := (28, 111))
      (A₀ := (171, 244)) (A₁ := (187, 247)) (A₂ := (12, 85)) (A₃ := (28, 111)) (A₄ := (3, 88))
      (A₅ := (72, 208)) (by norm_num) (by norm_num) le_rfl le_rfl
      (fun y hy hy' => (key y hy hy').1) hx fun hm => hx' ?_
    rwa [PlaneCertificate.innerSet, innerRegion_planeCertificate, innerArgRegion_planeCertificate]
  · refine realValue_le_of_shear (I₀ := (2, 256)) (I₁ := (2, 256)) (I₂ := (2, 256))
      (A₀ := (2, 254)) (A₁ := (2, 254)) (A₂ := (2, 254)) (A₃ := (2, 254)) (A₄ := (2, 254))
      (A₅ := (2, 254)) (by norm_num) (by norm_num) le_rfl (by norm_num) ?_ hx hx'
    intro y hy hy'
    refine (key y hy fun hm => hy' ⟨fun i => ?_, fun j => ?_⟩).2 hy'
    · obtain ⟨a, b⟩ := hm.1 i
      fin_cases i <;> simp at a b ⊢ <;> constructor <;> linarith
    · obtain ⟨a, b⟩ := hm.2 j
      fin_cases j <;> simp at a b ⊢ <;> constructor <;> linarith

theorem bounded_regionNumbers :
    RegionNumbers.Bounded sumData regionNumbers program 3 where
  valid := valid_planeCertificate
  program := program_planeCertificate
  outer _ hx := (realValue_le hx).1
  edge _ hx := (realValue_le hx).2
  line := lineCheck_planeCertificate
  segment := segmentCheck_planeCertificate
  value := valueCheck_planeCertificate

/-- The basis of both cores. -/
theorem basisMatrix_shellCore : CoreCertificate.basisMatrix (D := sumData) shellCore =
    CoreCertificate.basisMatrix (D := sumData) coreCertificate := by
  have h : shellCore.basis = coreCertificate.basis := rfl
  simp only [CoreCertificate.basisMatrix, h]

theorem det_shellCore_ne_zero : (Matrix.of shellCore.basis).det ≠ 0 := by decide +kernel

theorem radiusSq_le_shellCore : coreCertificate.radiusSq ≤ shellCore.radiusSq := by decide +kernel

theorem radiusSq_nonneg : 0 ≤ coreCertificate.radiusSq := by decide +kernel

/-- What the criterion asks of the core, at the saddle. -/
theorem coreLevel {u : ℂ} (hu : saddleData.root.IsRoot u) :
    RegionNumbers.CoreLevel sumData regionNumbers (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im)
      (planeEllipsoid (fun k => (saddleData.point u k).re)
        (CoreCertificate.basisMatrix (D := sumData) coreCertificate) coreCertificate.radiusSq) := by
  have hcore := coreTest_regionNumbers
  simp only [RegionNumbers.coreTest, Bool.and_eq_true, decide_eq_true_eq] at hcore
  obtain ⟨⟨⟨⟨hn, h32⟩, hlevel⟩, hB⟩, hK⟩ := hcore
  set x₀ : Fin 3 → ℝ := fun k => (saddleData.point u k).re
  set v : Fin 3 → ℝ := fun k => (saddleData.point u k).im
  have hz : complexPoint x₀ v = saddleData.point u := funext fun i => by
    simp [x₀, v, complexPoint_apply, Complex.re_add_im]
  have hP := PlaneData.fits_point hu saddleData_check saddleTest_planeCertificate
  have hin := CoreCertificate.planeEllipsoid_subset_innerSet (D := sumData) (C := shellCore) hP
    regionTest_shellCore
  have hfar := CoreCertificate.core_subset_planeEllipsoid (D := sumData) (C := shellCore)
    (x₀ := x₀) det_shellCore_ne_zero regionTest_shellCore
  have hdec := fun (w : Fin 3 → ℝ) (hw : sqSum w ≤ (shellCore.radiusSq : ℝ)) =>
    PlaneForm.potential_le (D := sumData) (x₀ := x₀) (v := v) hu saddleData_check shellCore_check
      shellForm_check hz
      (fun q => by rw [hz]; exact SaddleData.lineDeriv_eq_zero hu saddleData_check q) (w := w) hw
  rw [basisMatrix_shellCore] at hin hfar hdec
  have hmono :
      planeEllipsoid x₀ (CoreCertificate.basisMatrix (D := sumData) coreCertificate)
          coreCertificate.radiusSq ⊆
        planeEllipsoid x₀ (CoreCertificate.basisMatrix (D := sumData) coreCertificate)
          shellCore.radiusSq :=
    image_mono fun w hw => show sqSum w ≤ (shellCore.radiusSq : ℝ) from
      le_trans (show sqSum w ≤ (coreCertificate.radiusSq : ℝ) from hw)
        (Rat.cast_le.2 radiusSq_le_shellCore)
  refine ⟨⟨0, by simpa [sqSum] using radiusSq_nonneg, by simp⟩, fun x hx hx' => ?_,
    hmono.trans hin, measurableSet_planeEllipsoid, fun N hN => ?_⟩
  · exact PlaneCertificate.plane_le_of_shell valid_planeCertificate program_planeCertificate hP
      farCheck_planeCertificate
      (PlaneCertificate.value_le valid_planeCertificate hP valueCheck_planeCertificate)
      shellTest_planeCertificate hfar hdec hx hx'
  · exact CoreCertificate.le_re_setIntegral_core hn hu saddleData_check coreCertificate_check
      planeForm_check h32 hB hK (hlevel.trans hN)

/-- **Neither the sum of `6₃` at `exp (2πi / N)` nor its twist at the saddle vanishes from
`N = 400` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom sumData (saddleData.point u) 400 := by
  have hz : complexPoint (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im) = saddleData.point u := funext fun i => by
    simp [complexPoint_apply, Complex.re_add_im]
  have hP := PlaneData.fits_point hu saddleData_check saddleTest_planeCertificate
  have hI := coreLevel hu
  intro N hN
  refine ⟨RegionNumbers.sumAt_root_ne_zero regionNumbers_check bounded_regionNumbers hP
    isSplittable.rootPhase hI hN, ?_⟩
  have h := RegionNumbers.cuspTwist_root_ne_zero regionNumbers_check bounded_regionNumbers hP
    isSplittable.rootPhase hI hN
  rw [hz] at h
  exact h

end VolumeConjecture.ModularityAux.SixThree

end
