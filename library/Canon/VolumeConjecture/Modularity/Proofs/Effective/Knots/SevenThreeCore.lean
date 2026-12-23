/-
The core of the effective estimate of the sum of 7₃ in three indices, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenThree

/-!
# The core of `7₃` from the level `352` on

On the ellipsoid of the plane certificate, `(x - x₀) = B w` with `|w| ≤ 11 / 32`, the potential
falls by `0.58 |w|² / 2`, and at most `0.439` of the Gaussian main term is lost.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenThree.coreCertificate`, `planeForm`: the numbers.

## Main results

* `coreCertificate_check`, `planeForm_check`: the tests.
-/

noncomputable section

namespace VolumeConjecture.ModularityAux.SevenThree

/-- The numbers of the core: the ellipsoid of the plane certificate and the radius `11 / 32`. -/
def coreCertificate : CoreCertificate 3 5 where
  level := 352
  basis := ![![(167 / 512), (11 / 512), (109 / 1024)], ![(0), (199 / 1024), (109 / 1024)], ![(0),
      (0), (165 / 512)]]
  value := ![((-354748778977 / 549755813888), (-110116710265 / 137438953472)),
      ((-147879179757 / 274877906944), (71713731005 / 68719476736)),
      ((-774200664365 / 1099511627776), (445810994105 / 1099511627776)),
      ((-114816118755 / 274877906944), (-99647468441 / 1099511627776)),
      ((-601298113655 / 1099511627776), (-11113096315 / 34359738368))]
  error := ![(1 / 68719476736), (1 / 68719476736), (1 / 68719476736), (1 / 68719476736),
      (1 / 68719476736)]
  halfRe := ![(39 / 512), (7745 / 65536), (7261 / 65536), (6543 / 65536), (8317 / 65536)]
  halfIm := ![(2121 / 65536), (1875 / 65536), (1871 / 32768), (1309 / 16384), (3661 / 65536)]
  slab := ![(1935 / 32768), (563 / 8192), (2955 / 32768), (3107 / 32768), (16119 / 65536)]
  slabModulus := ![(370929 / 1048576), (119609 / 524288), (69617 / 131072), (926815 / 1048576),
      (112531 / 524288)]
  radiusSq := (121 / 1024)
  decay := (149 / 256)
  rate := (18933 / 32768)
  hessRe := (77731 / 16777216)
  hessIm := (9101 / 16777216)
  quadRe := (2367921 / 16777216)
  quadIm := (6559747 / 16777216)
  cubic := ![![![(18400), (-4378), (1646)], ![(-4378), (3522), (1558)], ![(1646), (1558),
      (-362)]], ![![(-4378), (3522), (1558)], ![(3522), (4085), (1215)], ![(1558), (1215),
      (-4222)]], ![![(1646), (1558), (-362)], ![(1558), (1215), (-4222)], ![(-362), (-4222),
      (-8887)]]]
  cubicErr := 1
  shareLinear := (1762061 / 16777216)
  shareCubic := (875967 / 8388608)
  shareConst := (472427 / 16777216)
  shareQuad := (38855 / 4194304)
  shareQuartic := ![(758939 / 16777216), (1548805 / 8388608), (210725 / 8388608),
      (19997 / 2097152), (1 / 16777216)]
  shareLength := ![(1 / 16777216), (1 / 16777216), (1 / 16777216), (397 / 4194304),
      (1 / 16777216)]
  tail := (295 / 4096)
  tailBound := (511 / 4096)
  rootRate := (11035835 / 8388608)
  rootTail := (62515673 / 16777216)
  rootTailBound := (47499547 / 16777216)
  order := ![13, 7, 14, 19, 29]
  orderBound := ![7, 4, 8, 11, 29]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 3 5 where
  share := (15 / 128)
  cubic := ![![![(28144), (5660), (12517)], ![(5660), (1012), (768)], ![(12517), (768), (1197)]],
      ![![(5660), (1012), (768)], ![(1012), (-12418), (-9615)], ![(768), (-9615), (-4223)]],
      ![![(12517), (768), (1197)], ![(768), (-9615), (-4223)], ![(1197), (-4223), (11181)]]]
  cubicErr := 2
  quartic := ⟨2017387616, 84217, [![![(101829), (15384), (41326)], ![(15384), (-3957), (3040)],
      ![(41326), (3040), (16696)]], ![![(3727), (8168), (-3017)], ![(8168), (-54889), (-33841)],
      ![(-3017), (-33841), (-23539)]], ![![(4589), (-4913), (6717)], ![(-4913), (9526), (9283)],
      ![(6717), (9283), (-53310)]], ![![(14338), (17607), (-22989)], ![(17607), (7359), (3013)],
      ![(-22989), (3013), (-5440)]], ![![(-4579), (4896), (875)], ![(4896), (-24259), (19986)],
      ![(875), (19986), (1549)]], ![![(0), (0), (0)], ![(0), (0), (0)], ![(0), (0), (0)]]]⟩
  remainder := ![(109611 / 16384), (2919439 / 65536), (26713 / 16384), (17347 / 65536),
      (34123 / 32768)]

theorem coreCertificate_check :
    CoreCertificate.check (D := reducedData) coreCertificate reducedSaddle planeCertificate.plane =
      true := by
  decide +kernel

theorem planeForm_check :
    PlaneForm.check (D := reducedData) planeForm coreCertificate reducedSaddle
      planeCertificate.plane = true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenThree

end
