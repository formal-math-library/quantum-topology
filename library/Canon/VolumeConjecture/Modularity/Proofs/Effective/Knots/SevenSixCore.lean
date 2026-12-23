/-
The core of the effective estimate of the sum of 7₆, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSix
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Saddle

/-!
# The core of `7₆` from the level `256` on

On `x = x₀ + B w` with `|w| ≤ 123 / 256`, which holds the ellipsoid of the plane certificate, the
potential falls by `0.62 |w|² / 2`, and at most `0.4` of the Gaussian main term is lost.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenSix.coreCertificate`, `planeForm`: the numbers.

## Main results

* `coreCertificate_check`, `planeForm_check`: the tests.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenSix (sumData saddleData)

namespace VolumeConjecture.ModularityAux.SevenSix

/-- The numbers of the core: `B` the inverse of the norm of the plane certificate and the radius
`123 / 256`, just above that of its ellipsoid. -/
def coreCertificate : CoreCertificate 3 6 where
  level := 256
  basis := ![![(64 / 233), (-64 / 45435), (4928 / 325035)], ![0, (64 / 195), (-128 / 1395)], ![0,
      0, (32 / 93)]]
  value := ![((-47955533245 / 68719476736), (48982003501 / 1099511627776)), ((-306819971193 /
      549755813888), (-72561938935 / 1099511627776)), ((-184963910177 / 549755813888),
      (-438125986997 / 1099511627776)), ((-885012206915 / 1099511627776), (174699168507 /
      274877906944)), ((-364791903711 / 549755813888), (438125986997 / 1099511627776)),
      ((-631412322005 / 1099511627776), (-122131562799 / 274877906944))]
  error := ![(1 / 2097152), (1 / 2097152), (1 / 2097152), (1 / 2097152), (1 / 2097152), (1 /
      2097152)]
  halfRe := ![(13657 / 65536), (3259 / 16384), (10731 / 65536), (8663 / 65536), (10731 / 65536),
      (10835 / 65536)]
  halfIm := ![(1629 / 32768), (5345 / 65536), (2175 / 65536), (917 / 32768), (2175 / 65536), (3389
      / 65536)]
  slab := ![(8883 / 65536), (8479 / 65536), (1745 / 16384), (5635 / 65536), (1745 / 16384), (7047
      / 65536)]
  slabModulus := ![(470265 / 524288), (896181 / 1048576), (269809 / 524288), (365359 / 1048576),
      (269809 / 524288), (502755 / 1048576)]
  radiusSq := (15129 / 65536)
  decay := (637 / 1024)
  rate := (39829 / 65536)
  hessRe := (76023 / 8388608)
  hessIm := (3963 / 8388608)
  quadRe := (13309629 / 16777216)
  quadIm := (3645427 / 8388608)
  cubic := ![![![4126, -1152, 41], ![-1152, -1026, -31], ![41, -31, 764]], ![![-1152, -1026, -31],
      ![-1026, 10005, -5277], ![-31, -5277, -976]], ![![41, -31, 764], ![-31, -5277, -976], ![764,
      -976, 10701]]]
  cubicErr := 1
  shareLinear := (825615 / 16777216)
  shareCubic := (563383 / 8388608)
  shareConst := (938055 / 16777216)
  shareQuad := (206751 / 16777216)
  shareQuartic := ![(102381 / 4194304), (26253 / 1048576), (450149 / 16777216), (1779737 /
      16777216), (450149 / 8388608), (18229 / 262144)]
  shareLength := ![(731 / 4194304), (1477 / 8388608), (1 / 16777216), (1 / 16777216), (1 /
      16777216), (1 / 16777216)]
  tail := (207 / 4096)
  tailBound := (171 / 2048)
  rootRate := (21520889 / 16777216)
  rootTail := (4664389 / 1048576)
  rootTailBound := (58061315 / 16777216)
  order := ![13, 13, 13, 13, 13, 13]
  orderBound := ![8, 8, 8, 8, 8, 8]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 3 6 where
  share := (9 / 64)
  cubic := ![![![28620, -3137, 2017], ![-3137, -3785, 771], ![2017, 771, -544]], ![![-3137, -3785,
      771], ![-3785, 15768, -12781], ![771, -12781, -904]], ![![2017, 771, -544], ![771, -12781,
      -904], ![-544, -904, 22967]]]
  cubicErr := 2
  quartic := ⟨732599759, 91776, [![![80979, 787, 3918], ![787, -9025, 4125], ![3918, 4125,
      -3897]], ![![7885, 553, 1435], ![553, 32452, -16086], ![1435, -16086, 57750]], ![![4750,
      2426, 1735], ![2426, 45033, -16008], ![1735, -16008, -35005]], ![![2009, -8906, -16671],
      ![-8906, -1737, -4451], ![-16671, -4451, -779]], ![![442, 4495, -6371], ![4495, 10277,
      12827], ![-6371, 12827, 1541]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]⟩
  remainder := ![(28019 / 65536), (30971 / 65536), (163269 / 65536), (542583 / 65536), (163269 /
      65536), (54757 / 16384)]

theorem coreCertificate_check :
    CoreCertificate.check (D := sumData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

theorem planeForm_check :
    PlaneForm.check (D := sumData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenSix
