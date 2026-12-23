/-
The cores of the effective estimate of the sum of 6₃, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ShellCertificates
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixThree
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Saddle

/-!
# The cores of `6₃` from the level `400` on

On the image of the ball of radius `306 / 1024` less than half of the Gaussian main term is lost.
On that of radius `334 / 1024`, which holds the ellipsoid of the plane certificate, the potential
falls by `0.637 |w|² / 2`.

## Main definitions

* `VolumeConjecture.ModularityAux.SixThree.coreCertificate`, `planeForm`: the numbers on the ball.
* `VolumeConjecture.ModularityAux.SixThree.shellCore`, `shellForm`: those on the larger ball.

## Main results

* `coreCertificate_check`, `planeForm_check`, `shellCore_check`, `shellForm_check`: the tests.
-/

noncomputable section

namespace VolumeConjecture.ModularityAux.SixThree

open Expansion.SixThree (sumData saddleData)

/-- The numbers of the core: `B` the inverse of the norm of the plane certificate. -/
def coreCertificate : CoreCertificate 3 6 where
  level := 400
  basis := ![![(64 / 233), (-1120 / 38911), (-257152 / 7743289)], ![(0), (32 / 167),
      (3072 / 33233)], ![(0), (0), (64 / 199)]]
  value := ![((-119163185629 / 1099511627776), (-450189914003 / 549755813888)), ((-1 / 2),
      (-378683504665 / 274877906944)), ((-980348442147 / 1099511627776),
      (450189914003 / 549755813888)), ((-668918999517 / 1099511627776),
      (307177095327 / 549755813888)), ((-231217372755 / 274877906944),
      (1319570773687 / 1099511627776)), ((-93778419283 / 274877906944),
      (-195163244973 / 1099511627776))]
  error := ![(1 / 68719476736), (1 / 68719476736), (1 / 68719476736), (1 / 68719476736),
      (1 / 68719476736), (1 / 68719476736)]
  halfRe := ![(681 / 8192), (4167 / 65536), (681 / 8192), (6299 / 65536), (5851 / 65536),
      (7821 / 65536)]
  halfIm := ![(1557 / 65536), (1055 / 65536), (1557 / 65536), (341 / 16384), (465 / 65536),
      (1105 / 32768)]
  slab := ![(2051 / 32768), (1569 / 32768), (2051 / 32768), (4743 / 65536), (4405 / 65536),
      (5889 / 65536)]
  slabModulus := ![(317049 / 1048576), (51415 / 262144), (317049 / 1048576), (496275 / 1048576),
      (45037 / 262144), (425507 / 524288)]
  radiusSq := (23409 / 262144)
  decay := (355 / 512)
  rate := (9895 / 16384)
  hessRe := (27007 / 8388608)
  hessIm := (29131 / 16777216)
  quadRe := (27227159 / 16777216)
  quadIm := (2291529 / 4194304)
  cubic := ![![![(2687), (-6765), (-1600)], ![(-6765), (-3321), (-1547)], ![(-1600), (-1547),
      (-1622)]], ![![(-6765), (-3321), (-1547)], ![(-3321), (3000), (845)], ![(-1547), (845),
      (-5215)]], ![![(-1600), (-1547), (-1622)], ![(-1547), (845), (-5215)], ![(-1622), (-5215),
      (-3154)]]]
  cubicErr := 1
  shareLinear := (538567 / 8388608)
  shareCubic := (442921 / 8388608)
  shareConst := (268669 / 8388608)
  shareQuad := (240359 / 16777216)
  shareQuartic := ![(723015 / 16777216), (644227 / 8388608), (723015 / 16777216),
      (327335 / 16777216), (3358919 / 16777216), (1 / 16777216)]
  shareLength := ![(1 / 16777216), (1 / 16777216), (1 / 16777216), (1 / 16777216),
      (7585 / 16777216), (1 / 16777216)]
  tail := (43 / 512)
  tailBound := (569 / 4096)
  rootRate := (10794239 / 8388608)
  rootTail := (28946143 / 8388608)
  rootTailBound := (11253401 / 4194304)
  order := ![10, 10, 10, 10, 10, 10]
  orderBound := ![6, 6, 6, 6, 6, 6]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 3 6 where
  share := (13 / 128)
  cubic := ![![![(30770), (-2184), (-3863)], ![(-2184), (-692), (-543)], ![(-3863), (-543),
      (-700)]], ![![(-2184), (-692), (-543)], ![(-692), (12524), (20961)], ![(-543), (20961),
      (-7473)]], ![![(-3863), (-543), (-700)], ![(-543), (20961), (-7473)], ![(-700), (-7473),
      (29279)]]]
  cubicErr := 2
  quartic := ⟨1502318197, 55532, [![![(-2954), (1494), (-924)], ![(1494), (53970), (-46758)],
      ![(-924), (-46758), (83771)]], ![![(46421), (-1107), (-1874)], ![(-1107), (-67111),
      (-44782)], ![(-1874), (-44782), (-5120)]], ![![(-84508), (-1919), (9249)], ![(-1919),
      (-30729), (-20767)], ![(9249), (-20767), (-6092)]], ![![(-1854), (-6417), (-3643)],
      ![(-6417), (-25710), (16604)], ![(-3643), (16604), (35182)]], ![![(-4929), (8730), (-24923)],
      ![(8730), (-737), (-1075)], ![(-24923), (-1075), (-1761)]], ![![(0), (1), (0)], ![(1), (0),
      (0)], ![(0), (0), (0)]]]⟩
  remainder := ![(82851 / 8192), (162663 / 4096), (82851 / 8192), (85465 / 32768),
      (1523609 / 32768), (26153 / 65536)]

/-- The numbers on the larger ball: those of the core with wider ranges. -/
def shellCore : CoreCertificate 3 6 :=
  { coreCertificate with
    halfRe := ![(5947 / 65536), (1137 / 16384), (5947 / 65536), (6875 / 65536), (3193 / 32768),
        (1067 / 8192)]
    halfIm := ![(1699 / 65536), (9 / 512), (1699 / 65536), (93 / 4096), (127 / 16384),
        (603 / 16384)]
    slabModulus := ![(314369 / 1048576), (51415 / 262144), (314369 / 1048576), (495917 / 1048576),
        (89619 / 524288), (848811 / 1048576)]
    radiusSq := (27889 / 262144)
    decay := (653 / 1024)
    rate := (33317 / 65536)
    shareLinear := (587009 / 8388608)
    shareCubic := (286755 / 4194304)
    shareConst := (329077 / 8388608)
    shareQuad := (142771 / 8388608)
    shareQuartic := ![(127549 / 2097152), (454599 / 4194304), (127549 / 2097152),
        (28873 / 1048576), (148139 / 524288), (1 / 16777216)]
    shareLength := ![(1 / 16777216), (1 / 16777216), (1 / 16777216), (1 / 16777216),
        (2067 / 4194304), (1 / 16777216)]
    tail := (9 / 128)
    tailBound := (567 / 4096)
    rootRate := (23530273 / 16777216)
    rootTail := (63270851 / 16777216)
    rootTailBound := (45092923 / 16777216)
    orderBound := ![5, 5, 5, 5, 5, 5] }

/-- The numbers of the quadratic bound of the potential over the larger ball. -/
def shellForm : PlaneForm 3 6 :=
  { planeForm with
    share := (15 / 128)
    remainder := ![(96549 / 8192), (3073607 / 65536), (96549 / 8192), (12209 / 4096),
      (3786003 / 65536), (29279 / 65536)] }

/-- The core certificate passes its test. -/
theorem coreCertificate_check :
    CoreCertificate.check (D := sumData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

/-- The bound of the decay passes its test. -/
theorem planeForm_check :
    PlaneForm.check (D := sumData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

/-- The numbers on the larger ball pass their test. -/
theorem shellCore_check :
    CoreCertificate.check (D := sumData) shellCore saddleData planeCertificate.plane = true :=
  CoreCertificate.check_resize (D := sumData) coreCertificate_check rfl (by decide +kernel)
    (by decide +kernel)

/-- The bound of the decay on the larger ball passes its test. -/
theorem shellForm_check :
    PlaneForm.check (D := sumData) shellForm shellCore saddleData planeCertificate.plane =
      true :=
  PlaneForm.check_resize (D := sumData) planeForm_check rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end VolumeConjecture.ModularityAux.SixThree

end
