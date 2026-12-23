/-
The core of the effective estimate of the sum of 6₂, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixTwo
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Saddle

/-!
# The core of `6₂` from the level `420` on

On the ellipsoid of the plane certificate, `(x - x₀) = B w` with `|w|` up to about `0.36`, the
potential falls by `0.689 |w|² / 2`, and at most `0.335` of the Gaussian main term is lost.

## Main definitions

* `VolumeConjecture.ModularityAux.SixTwo.coreCertificate`, `planeForm`: the numbers.

## Main results

* `coreCertificate_check`, `planeForm_check`: the tests.
-/

noncomputable section

open VolumeConjecture.Expansion.SixTwo (sumData saddleData)

namespace VolumeConjecture.ModularityAux.SixTwo

/-- The numbers of the core: `B` is the inverse of the norm of the plane certificate, and the
squared radius is slightly above that of its ellipsoid. -/
def coreCertificate : CoreCertificate 3 5 where
  level := 420
  basis := ![![(16 / 47), (-25 / 611), (-4050 / 40937)], ![(0), (4 / 13), (280 / 2613)], ![(0),
      (0), (64 / 201)]]
  value := ![((-31189721603 / 68719476736), (-442807387627 / 1099511627776)),
      ((-201267862917 / 274877906944), (-518876565915 / 1099511627776)),
      ((-37529755133 / 68719476736), (442807387627 / 1099511627776)),
      ((-1060933486919 / 1099511627776), (683782195003 / 1099511627776)),
      ((-648641187385 / 1099511627776), (40853245953 / 1099511627776))]
  error := ![(1 / 68719476736), (1 / 68719476736), (1 / 68719476736), (1 / 68719476736),
      (1 / 68719476736)]
  halfRe := ![(8431 / 65536), (7523 / 65536), (8431 / 65536), (4409 / 32768), (4809 / 32768)]
  halfIm := ![(691 / 16384), (259 / 8192), (691 / 16384), (3919 / 65536), (4447 / 65536)]
  slab := ![(321 / 4096), (2291 / 32768), (321 / 4096), (5371 / 65536), (5859 / 65536)]
  slabModulus := ![(78663 / 131072), (277815 / 524288), (78663 / 131072), (37733 / 131072),
      (980769 / 1048576)]
  radiusSq := (68127 / 524288)
  decay := (353 / 512)
  rate := (19749 / 32768)
  hessRe := (97715 / 16777216)
  hessIm := (190553 / 16777216)
  quadRe := (21528331 / 16777216)
  quadIm := (14596725 / 16777216)
  cubic := ![![![(-9412), (2214), (6454)], ![(2214), (2141), (-820)], ![(6454), (-820), (511)]],
      ![![(2214), (2141), (-820)], ![(2141), (-6386), (-5134)], ![(-820), (-5134), (4871)]],
      ![![(6454), (-820), (511)], ![(-820), (-5134), (4871)], ![(511), (4871), (-16893)]]]
  cubicErr := 1
  shareLinear := (204587 / 4194304)
  shareCubic := (1372115 / 16777216)
  shareConst := (23793 / 1048576)
  shareQuad := (208899 / 4194304)
  shareQuartic := ![(297549 / 16777216), (536189 / 16777216), (297549 / 16777216),
      (2741177 / 16777216), (60513 / 4194304)]
  shareLength := ![(1 / 16777216), (1 / 16777216), (1 / 16777216), (2501 / 8388608),
      (699 / 8388608)]
  tail := (225 / 4096)
  tailBound := (373 / 4096)
  rootRate := (5402719 / 4194304)
  rootTail := (17895699 / 4194304)
  rootTailBound := (27798125 / 8388608)
  order := ![10, 10, 10, 10, 10]
  orderBound := ![6, 6, 6, 6, 6]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 3 5 where
  share := (3 / 32)
  cubic := ![![![(16340), (-899), (-10899)], ![(-899), (-24), (2414)], ![(-10899), (2414),
      (-3514)]], ![![(-899), (-24), (2414)], ![(-24), (18222), (-12355)], ![(2414), (-12355),
      (1356)]], ![![(-10899), (2414), (-3514)], ![(2414), (-12355), (1356)], ![(-3514), (1356),
      (18176)]]]
  cubicErr := 2
  quartic := ⟨2087489715, 57680, [![![(5671), (5212), (-9765)], ![(5212), (-84231), (35144)],
      ![(-9765), (35144), (1033)]], ![![(59171), (-9474), (-25515)], ![(-9474), (9773), (924)],
      ![(-25515), (924), (22374)]], ![![(-28425), (-9795), (-9988)], ![(-9795), (3412), (4439)],
      ![(-9988), (4439), (42241)]], ![![(-4338), (26904), (-11697)], ![(26904), (13147), (8848)],
      ![(-11697), (8848), (1105)]], ![![(12613), (8111), (21296)], ![(8111), (963), (4538)],
      ![(21296), (4538), (21288)]], ![![(0), (0), (0)], ![(0), (0), (0)], ![(0), (0), (0)]]]⟩
  remainder := ![(27131 / 16384), (38769 / 16384), (27131 / 16384), (106681 / 8192),
      (19599 / 65536)]

theorem coreCertificate_check :
    CoreCertificate.check (D := sumData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

theorem planeForm_check :
    PlaneForm.check (D := sumData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SixTwo
