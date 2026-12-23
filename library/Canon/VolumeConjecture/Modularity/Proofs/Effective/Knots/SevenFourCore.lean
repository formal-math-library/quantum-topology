/-
The core of the effective estimate of the sum of 7₄, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenFour
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Saddle

/-!
# The core of `7₄` from the level `256` on

On the ellipsoid `(x - x₀) = B w`, `|w| ≤ 111 / 256`, with `B` the inverse of the norm of the plane
certificate, the potential falls by `0.648 |w|² / 2`, and at most `0.5414` of the Gaussian main
term is lost.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenFour.coreCertificate`, `planeForm`: the numbers.

## Main results

* `coreCertificate_check`, `planeForm_check`: the tests.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenFour (sumData saddleData)

namespace VolumeConjecture.ModularityAux.SevenFour

/-- The numbers of the core, with `B` the inverse of the norm of the plane certificate. -/
def coreCertificate : CoreCertificate 3 5 where
  level := 256
  basis := ![![(64 / 363), (-20 / 1573), (-3760 / 325611)], ![(0), (4 / 13), (-80 / 2691)],
      ![(0), (0), (64 / 207)]]
  value := ![((-737240643331 / 1099511627776), (-882088214471 / 1099511627776)),
      ((-624227653811 / 1099511627776), (-75205279447 / 549755813888)),
      ((-511214664291 / 1099511627776), (581267096683 / 1099511627776)),
      ((-624227653811 / 1099511627776), (-75205279447 / 549755813888)),
      ((-511214664291 / 1099511627776), (581267096683 / 1099511627776))]
  error := ![(1 / 68719476736), (1 / 68719476736), (1 / 68719476736), (1 / 68719476736),
      (1 / 68719476736)]
  halfRe := ![(2517 / 32768), (8785 / 65536), (10405 / 65536), (4393 / 32768), (10407 / 65536)]
  halfIm := ![(2041 / 65536), (2997 / 32768), (4975 / 65536), (5995 / 65536), (311 / 4096)]
  slab := ![(907 / 16384), (6331 / 65536), (1875 / 16384), (1583 / 16384), (7501 / 65536)]
  slabModulus := ![(377919 / 1048576), (439899 / 524288), (399051 / 1048576), (879771 / 1048576),
      (99751 / 262144)]
  radiusSq := (12321 / 65536)
  decay := (83 / 128)
  rate := (35593 / 65536)
  hessRe := (49081 / 16777216)
  hessIm := (689 / 2097152)
  quadRe := (1907685 / 2097152)
  quadIm := (14065129 / 16777216)
  cubic := ![![![(-4131), (-5373), (-4880)], ![(-5373), (7593), (-1822)], ![(-4880), (-1822),
      (7947)]], ![![(-5373), (7593), (-1822)], ![(7593), (-7218), (2035)], ![(-1822), (2035),
      (1018)]], ![![(-4880), (-1822), (7947)], ![(-1822), (2035), (1018)], ![(7947), (1018),
      (-7669)]]]
  cubicErr := 1
  shareLinear := (698657 / 8388608)
  shareCubic := (2132557 / 16777216)
  shareConst := (626023 / 16777216)
  shareQuad := (411455 / 16777216)
  shareQuartic := ![(618585 / 16777216), (277977 / 16777216), (951791 / 8388608),
      (278177 / 16777216), (1905009 / 16777216)]
  shareLength := ![(1 / 16777216), (1 / 16777216), (5913 / 16777216), (1 / 16777216),
      (2957 / 8388608)]
  tail := (255 / 4096)
  tailBound := (235 / 2048)
  rootRate := (11382761 / 8388608)
  rootTail := (67240329 / 16777216)
  rootTailBound := (49528023 / 16777216)
  order := ![13, 13, 13, 13, 13]
  orderBound := ![7, 7, 7, 7, 7]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 3 5 where
  share := (1 / 16)
  cubic := ![![![(-10032), (-2229), (-2024)], ![(-2229), (5096), (1904)], ![(-2024), (1904),
      (4730)]], ![![(-2229), (5096), (1904)], ![(5096), (-5313), (-1496)], ![(1904), (-1496),
      (-1680)]], ![![(-2024), (1904), (4730)], ![(1904), (-1496), (-1680)], ![(4730), (-1680),
      (-4856)]]]
  cubicErr := 2
  quartic := ⟨1447890343, 23262, [![![59961, -15456, -14039], ![-15456, 9438, 4506], ![-14039, 4506,
      8570]], ![![18325, 10835, 9878], ![10835, -18180, -21616], ![9878, -21616, -14014]], ![![-13,
      -21750, 23934], ![-21750, 4995, -462], ![23934, -462, -4965]], ![![9429, 14229, 12919],
      ![14229, 8516, 11408], ![12919, 11408, 6303]], ![![2, -2253, 2486], ![-2253, -21595, 2091],
      ![2486, 2091, 21588]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]⟩
  remainder := ![(225065 / 32768), (28373 / 65536), (358189 / 65536), (28379 / 65536),
      (179157 / 32768)]

theorem coreCertificate_check :
    CoreCertificate.check (D := sumData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

theorem planeForm_check :
    PlaneForm.check (D := sumData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SevenFour

end
