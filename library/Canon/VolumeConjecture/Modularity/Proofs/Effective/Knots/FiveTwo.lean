/-
The effective non-vanishing of the sum and the twist of 5₂, from certificates.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.HighLevels
import Canon.VolumeConjecture.Modularity.Proofs.Knots.FiveTwo

/-!
# The certificates of `5₂` from the level `256` on

The levels that the criterion of non-vanishing asks of the sum of `5₂` from the level `256` on:
`0.077` below the value at the saddle on the torus off the inner region, on the lines and on the
segments over the shell, `0.092` nearer than `2/256` to the ends, and `0.045` on the plane off the
ellipsoid of radius `0.35`.  On that ellipsoid the potential falls by `0.642 |w|² / 2`, and less
than a fifth of the Gaussian main term is lost.

## Main definitions

* `VolumeConjecture.ModularityAux.FiveTwo.planeCertificate`, `regionNumbers`: the levels, and the
  budget over the region.
* `VolumeConjecture.ModularityAux.FiveTwo.coreCertificate`, `planeForm`: the numbers of the core.

## Main results

* `VolumeConjecture.ModularityAux.FiveTwo.nonvanishingFrom`: neither the sum at `exp (2πi / N)` nor
  the twist at the saddle vanishes from the level `256` on.
-/

noncomputable section

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.FiveTwo

/-- The data: the slant in units of `2⁻¹²`, the boxes of the saddle, and the norm, the upper
triangular factor of the form on the plane. -/
def planeCertificate : PlaneCertificate 2 where
  plane :=
    { slant := ![![1322, -1932], ![-1303, 102]]
      saddleRe := [(29365, 29367), (109584, 109586)]
      saddleIm := [(46922, 46934), (70386, 70398)] }
  region := [(1, 112), (166, 247)]
  argRegion := [(166, 247), (1, 112), (90, 229)]
  height := 52429
  level := 399500000
  planeLevel := 433500000
  saddleLevel := 482820000
  norm := [[(191, 0), (0, 86)], [(0, 0), (229, 0)]]
  radius := 359

/-- The level nearer than `2 / 256` to the ends, in units of `2⁻³⁰`. -/
def edgeLevel : ℕ := 383500000

/-- The budget and the numbers over the region. -/
def regionNumbers : RegionNumbers 2 3 where
  cert := planeCertificate
  budget :=
    { level := 256
      root := 16
      det := 119 / 100
      volume := 1372 / 10000
      height := 50001 / 1000000
      flux := 269 / 1000
      core := 7 / 100
      outside := ⟨7 / 5, 0, 77 / 1000⟩
      facets := ⟨13 / 4, 0, 77 / 1000⟩
      plane := ⟨8 / 5, 0, 45 / 1000⟩ }
  logSine := ![152 / 100, 3716 / 1000, 6932 / 10000]
  edgeLogSine := ![302 / 100, 302 / 100, 331 / 100]
  centreLogSine := ![6932 / 10000, 6932 / 10000, 6932 / 10000]
  edge := 2
  outerLevel := 399500000
  edgeLevel := edgeLevel
  centre := 361 / 1000

/-- The numbers of the core: the ellipsoid of the plane certificate, `B` the inverse of its norm
and the radius `45 / 128`. -/
def coreCertificate : CoreCertificate 2 3 where
  level := 256
  basis := ![![(64 / 191), (5504 / 43739)], ![0, (64 / 229)]]
  value := ![((-134757428095 / 1099511627776), (-204746043371 / 274877906944)),
      ((-371240229019 / 1099511627776), (618232861573 / 1099511627776)),
      ((-252998828557 / 549755813888), (-200751311911 / 1099511627776))]
  error := ![(1 / 68719476736), (1 / 68719476736), (1 / 68719476736)]
  halfRe := ![(805 / 8192), (8247 / 65536), (4247 / 32768)]
  halfIm := ![(643 / 16384), (815 / 16384), (2563 / 32768)]
  slab := ![(161 / 2048), (3299 / 32768), (6795 / 65536)]
  slabModulus := ![(73049 / 262144), (49499 / 131072), (406313 / 524288)]
  radiusSq := (2025 / 16384)
  decay := (329 / 512)
  rate := (20993 / 32768)
  hessRe := (93739 / 16777216)
  hessIm := (3955 / 16777216)
  quadRe := 0
  quadIm := 0
  cubic := ![![![8846, -331], ![-331, 5917]], ![![-331, 5917], ![5917, -10499]]]
  cubicErr := 1
  shareLinear := (758559 / 8388608)
  shareCubic := (665453 / 8388608)
  shareConst := (127329 / 8388608)
  shareQuad := (8731 / 16777216)
  shareQuartic := ![(2371563 / 16777216), (1208103 / 16777216), (1 / 16777216)]
  shareLength := ![(1 / 16777216), (1 / 16777216), (1 / 16777216)]
  tail := (129 / 2048)
  tailBound := (101 / 1024)
  rootRate := (20960791 / 16777216)
  rootTail := (66848253 / 16777216)
  rootTailBound := (26710329 / 8388608)
  order := ![10, 10, 10]
  orderBound := ![6, 6, 6]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 2 3 where
  share := (3 / 32)
  cubic := ![![![15200, 10500], ![10500, -3620]], ![![10500, -3620], ![-3620, -26318]]]
  cubicErr := 2
  quartic := ⟨2134039933, 70302, [![![11590, 23293], ![23293, 82239]], ![![-71156, -14055],
      ![-14055, 17989]], ![![0, 0], ![0, 0]]]⟩
  remainder := ![(667067 / 65536), (300237 / 65536), (8237 / 16384)]

theorem valid_planeCertificate : planeCertificate.valid fiveTwoData = true := by decide +kernel

/-- The real values off the inner region. -/
theorem outerCheck_planeCertificate :
    PlaneProgram.outerCheck 2 (planeCertificate.program fiveTwoData) planeCertificate.innerRegion
      (planeCertificate.innerArgRegion fiveTwoData) planeCertificate.level = true := by
  decide +kernel

/-- The real values near the ends. -/
theorem edgeCheck_planeCertificate :
    PlaneProgram.outerCheck 2 (planeCertificate.program fiveTwoData) (List.replicate 2 (2, 256))
      (List.replicate 3 (2, 256 - 2)) edgeLevel = true := by
  decide +kernel

/-- The segments over the shell. -/
theorem segmentCheck_planeCertificate :
    planeCertificate.segmentCheck fiveTwoData (planeCertificate.program fiveTwoData) = true := by
  decide +kernel

/-- The lines over the region. -/
theorem lineCheck_planeCertificate : planeCertificate.lineCheck fiveTwoData = true := by
  decide +kernel

/-- The plane off the ellipsoid. -/
theorem farCheck_planeCertificate :
    planeCertificate.farCheck (planeCertificate.program fiveTwoData) = true := by
  decide +kernel

/-- The value at the saddle, from eight pieces of the segment above it. -/
theorem valueCheck_planeCertificate : planeCertificate.valueCheck fiveTwoData 3 = true := by
  decide +kernel

theorem regionNumbers_check :
    RegionNumbers.check fiveTwoData regionNumbers = true := by
  decide +kernel

theorem coreCertificate_check :
    CoreCertificate.check (D := fiveTwoData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

theorem planeForm_check :
    PlaneForm.check (D := fiveTwoData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

theorem saddleTest_planeCertificate : planeCertificate.plane.saddleTest saddleData = true := by
  decide +kernel

theorem regionTest_coreCertificate :
    CoreCertificate.regionTest (D := fiveTwoData) coreCertificate fiveTwoData planeCertificate =
      true := by
  decide +kernel

theorem coreTest_regionNumbers :
    RegionNumbers.coreTest fiveTwoData regionNumbers coreCertificate saddleData = true := by
  decide +kernel

/-- The tests of the plane certificate. -/
theorem tested_regionNumbers :
    RegionNumbers.Tested fiveTwoData regionNumbers (planeCertificate.program fiveTwoData) 3 :=
  { valid := valid_planeCertificate
    program := rfl
    outer := outerCheck_planeCertificate
    edge := edgeCheck_planeCertificate
    line := lineCheck_planeCertificate
    segment := segmentCheck_planeCertificate
    far := farCheck_planeCertificate
    value := valueCheck_planeCertificate }

/-- **The sum and the twist of `5₂` do not vanish from the level `256` on.** -/
theorem nonvanishingFrom {u : ℂ} (hu : saddleData.root.IsRoot u) :
    NonvanishingFrom fiveTwoData (saddleData.point u) 256 :=
  RegionNumbers.nonvanishing_of_certificates (D := fiveTwoData) (X := regionNumbers)
    (C := coreCertificate) (F := planeForm) (S := saddleData) hu saddleData_check
    hasRootPhase_fiveTwo regionNumbers_check tested_regionNumbers
    coreCertificate_check planeForm_check saddleTest_planeCertificate regionTest_coreCertificate
    coreTest_regionNumbers

end VolumeConjecture.ModularityAux.FiveTwo

end
