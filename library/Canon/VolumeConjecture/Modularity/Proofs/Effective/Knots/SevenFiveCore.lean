/-
The core of the effective estimate of the sum of 7₅, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenFive
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Saddle

/-!
# The core of `7₅` from the level `256` on

On the ellipsoid of the plane certificate, `(x - x₀) = B w` with `|w| ≤ 405 / 1024`, the
potential falls by at least `0.598 |w|² / 2`.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenFive.coreCertificate`, `planeForm`: the numbers.

## Main results

* `coreCertificate_check`, `planeForm_check`: the tests.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenFive (sumData saddleData)

namespace VolumeConjecture.ModularityAux.SevenFive

/-- The numbers of the core: the ellipsoid of the plane certificate, `B` the inverse of its
norm and the radius `405 / 1024`. -/
def coreCertificate : CoreCertificate 3 5 where
  level := 256
  basis := ![![(16 / 55), (16 / 2475), (-6328 / 230175)], ![(0), (32 / 135), (1024 / 12555)],
      ![(0), (0), (32 / 93)]]
  value := ![((-469792541183 / 1099511627776), (-98646680603 / 137438953472)),
      ((-78171326077 / 274877906944), (666077274665 / 1099511627776)),
      ((-311442411519 / 549755813888), (-174447653201 / 1099511627776)),
      ((-746839155787 / 1099511627776), (-467975039863 / 549755813888)),
      ((-289301442523 / 549755813888), (-264058478827 / 1099511627776))]
  error := ![(1 / 2097152), (1 / 2097152), (1 / 2097152), (1 / 2097152), (1 / 2097152)]
  halfRe := ![(3249 / 32768), (947 / 8192), (10029 / 65536), (8919 / 65536), (9169 / 65536)]
  halfIm := ![(2127 / 65536), (1529 / 65536), (1477 / 32768), (2741 / 65536), (2307 / 32768)]
  slab := ![(1027 / 16384), (4789 / 65536), (6339 / 65536), (2819 / 32768), (1449 / 16384)]
  slabModulus := ![(208015 / 524288), (221279 / 524288), (53251 / 65536), (255697 / 1048576),
      (779305 / 1048576)]
  radiusSq := (82013 / 524288)
  decay := (613 / 1024)
  rate := (38705 / 65536)
  hessRe := (119063 / 16777216)
  hessIm := (6507 / 16777216)
  quadRe := (8172081 / 16777216)
  quadIm := (3687637 / 16777216)
  cubic := ![![![(-724), (-242), (-1539)], ![(-242), (620), (1519)], ![(-1539), (1519), (557)]],
      ![![(-242), (620), (1519)], ![(620), (-9155), (3083)], ![(1519), (3083), (-3590)]],
      ![![(-1539), (1519), (557)], ![(1519), (3083), (-3590)], ![(557), (-3590), (8602)]]]
  cubicErr := 1
  shareLinear := (1864665 / 16777216)
  shareCubic := (1365091 / 16777216)
  shareConst := (377723 / 8388608)
  shareQuad := (14475 / 2097152)
  shareQuartic := ![(133173 / 2097152), (370943 / 4194304), (167261 / 8388608),
      (3332883 / 16777216), (1 / 16777216)]
  shareLength := ![(1 / 16777216), (1 / 16777216), (2929 / 16777216), (1 / 16777216),
      (1 / 16777216)]
  tail := (153 / 2048)
  tailBound := (519 / 4096)
  rootRate := (10915569 / 8388608)
  rootTail := (61381741 / 16777216)
  rootTailBound := (5891505 / 2097152)
  order := ![8, 8, 8, 8, 8]
  orderBound := ![5, 5, 5, 5, 5]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 3 5 where
  share := (15 / 128)
  cubic := ![![![(29919), (3964), (-1043)], ![(3964), (-3921), (-1366)], ![(-1043), (-1366),
      (223)]], ![![(3964), (-3921), (-1366)], ![(-3921), (-16831), (-9716)], ![(-1366), (-9716),
      (-929)]], ![![(-1043), (-1366), (223)], ![(-1366), (-9716), (-929)], ![(223), (-929),
      (29610)]]]
  cubicErr := 2
  quartic := ⟨1642940905, 143002, [![![(1197), (-1048), (-563)], ![(-1048), (-1166), (50)],
      ![(-563), (50), (103787)]], ![![(-89560), (-1856), (7876)], ![(-1856), (9781), (4168)],
      ![(7876), (4168), (1187)]], ![![(8946), (6766), (-2411)], ![(6766), (65845), (26318)],
      ![(-2411), (26318), (722)]], ![![(-5478), (8984), (-27128)], ![(8984), (-3665), (722)],
      ![(-27128), (722), (-92)]], ![![(150), (-20539), (-6496)], ![(-20539), (-1944), (7099)],
      ![(-6496), (7099), (-516)]], ![![(0), (0), (0)], ![(0), (0), (0)], ![(0), (0), (0)]]]⟩
  remainder := ![(104079 / 16384), (320741 / 65536), (32409 / 65536), (456155 / 16384),
      (12103 / 16384)]

theorem coreCertificate_check :
    CoreCertificate.check (D := sumData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

theorem planeForm_check :
    PlaneForm.check (D := sumData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenFive
