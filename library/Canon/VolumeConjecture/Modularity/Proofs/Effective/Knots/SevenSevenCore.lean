/-
The core of the effective estimate of the sum of 7₇, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ShellCertificates
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SevenSeven
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Saddle

/-!
# The core of `7₇` from the level `320` on

On the ellipsoid `(x - x₀) = B w`, `|w| ≤ 463 / 1024`, with `B` the inverse of the norm of the
plane certificate, the potential falls by `0.635 |w|² / 2`, and at most `0.458` of the Gaussian
main term is lost.  On the larger ball `|w| ≤ 558 / 1024` it falls by `0.506 |w|² / 2`, which
reaches the gap of the levels outside the smaller one.

## Main definitions

* `VolumeConjecture.ModularityAux.SevenSeven.coreCertificate`, `planeForm`: the numbers.
* `VolumeConjecture.ModularityAux.SevenSeven.shellCertificate`, `shellForm`: those of the
  larger ball.

## Main results

* `coreCertificate_check`, `planeForm_check`, `shellCertificate_check`, `shellForm_check`: the
  tests.
-/

noncomputable section

open VolumeConjecture.Expansion.SevenSeven (sumData saddleData)

namespace VolumeConjecture.ModularityAux.SevenSeven

/-- The numbers of the core, with `B` the inverse of the norm of the plane certificate. -/
def coreCertificate : CoreCertificate 4 7 where
  level := 320
  basis := ![![(64 / 201), (-2624 / 34371), (88832 / 1959147), (-6687680 / 378115371)], ![(0), (64
      / 171), (-832 / 9747), (108928 / 1881171)], ![(0), (0), (64 / 171), (-3328 / 33003)], ![(0),
      (0), (0), (64 / 193)]]
  value := ![((-554273008043 / 1099511627776), (-7305715201 / 68719476736)), ((-554273008043 /
      1099511627776), (-7305715201 / 68719476736)), ((-696220321787 / 1099511627776),
      (-252934635673 / 1099511627776)), ((-665068874575 / 1099511627776), (-557280763503 /
      1099511627776)), ((-316741925511 / 549755813888), (168783167987 / 549755813888)),
      ((-316741925511 / 549755813888), (168783167987 / 549755813888)), ((-434442753201 /
      1099511627776), (557280763503 / 1099511627776))]
  error := ![(1 / 2097152), (1 / 2097152), (1 / 2097152), (1 / 2097152), (1 / 2097152), (1 /
      2097152), (1 / 2097152)]
  halfRe := ![(13031 / 65536), (6515 / 32768), (3517 / 16384), (4905 / 32768), (719 / 4096), (5743
      / 32768), (9827 / 65536)]
  halfIm := ![(1205 / 16384), (4821 / 65536), (119 / 2048), (183 / 4096), (1265 / 32768), (2529 /
      65536), (2929 / 65536)]
  slab := ![(8055 / 65536), (8055 / 65536), (8697 / 65536), (379 / 4096), (889 / 8192), (7101 /
      65536), (6075 / 65536)]
  slabModulus := ![(216227 / 262144), (216227 / 262144), (672179 / 1048576), (120297 / 262144),
      (326115 / 524288), (652663 / 1048576), (480697 / 1048576)]
  radiusSq := (214369 / 1048576)
  decay := (651 / 1024)
  rate := (39219 / 65536)
  hessRe := (163553 / 16777216)
  hessIm := (2843 / 4194304)
  quadRe := (18660977 / 16777216)
  quadIm := (12538309 / 16777216)
  cubic := ![![![(5418), (-3413), (2120), (-685)], ![(-3413), (-2800), (-54), (-442)], ![(2120),
      (-54), (-1294), (276)], ![(-685), (-442), (276), (70)]], ![![(-3413), (-2800), (-54),
      (-442)], ![(-2800), (7361), (2965), (-1779)], ![(-54), (2965), (3318), (-417)], ![(-442),
      (-1779), (-417), (631)]], ![![(2120), (-54), (-1294), (276)], ![(-54), (2965), (3318),
      (-417)], ![(-1294), (3318), (1601), (-4452)], ![(276), (-417), (-4452), (-136)]],
      ![![(-685), (-442), (276), (70)], ![(-442), (-1779), (-417), (631)], ![(276), (-417),
      (-4452), (-136)], ![(70), (631), (-136), (7383)]]]
  cubicErr := 1
  shareLinear := (370041 / 8388608)
  shareCubic := (1058117 / 16777216)
  shareConst := (286733 / 8388608)
  shareQuad := (367307 / 16777216)
  shareQuartic := ![(110799 / 4194304), (110777 / 4194304), (826863 / 16777216), (480885 /
      8388608), (809979 / 16777216), (201131 / 4194304), (969441 / 16777216)]
  shareLength := ![(573 / 4194304), (573 / 4194304), (2849 / 16777216), (1 / 16777216), (1 /
      16777216), (1 / 16777216), (1 / 16777216)]
  tail := (125 / 2048)
  tailBound := (209 / 2048)
  rootRate := (2710951 / 2097152)
  rootTail := (67909403 / 16777216)
  rootTailBound := (52518435 / 16777216)
  order := ![13, 13, 13, 13, 13, 13, 13]
  orderBound := ![7, 7, 7, 7, 7, 7, 7]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 4 7 where
  share := (9 / 64)
  cubic := ![![![(19340), (-10992), (3414), (-1862)], ![(-10992), (-5049), (-773), (-38)],
      ![(3414), (-773), (-62), (174)], ![(-1862), (-38), (174), (-109)]], ![![(-10992), (-5049),
      (-773), (-38)], ![(-5049), (13143), (-11820), (3535)], ![(-773), (-11820), (-4266),
      (-1002)], ![(-38), (3535), (-1002), (-49)]], ![![(3414), (-773), (-62), (174)], ![(-773),
      (-11820), (-4266), (-1002)], ![(-62), (-4266), (12304), (-12733)], ![(174), (-1002),
      (-12733), (-1028)]], ![![(-1862), (-38), (174), (-109)], ![(-38), (3535), (-1002), (-49)],
      ![(174), (-1002), (-12733), (-1028)], ![(-109), (-49), (-1028), (24959)]]]
  cubicErr := 2
  quartic := ⟨1069759561, 105766, [![![(32412), (-9088), (5467), (-2244)], ![(-9088), (5147),
      (-2521), (2024)], ![(5467), (-2521), (5166), (-4326)], ![(-2244), (2024), (-4326),
      (66216)]], ![![(59341), (-16630), (9755), (-3898)], ![(-16630), (8491), (-3712), (1358)],
      ![(9755), (-3712), (-165), (1221)], ![(-3898), (1358), (1221), (-36341)]], ![![(6384),
      (-3909), (-964), (-28)], ![(-3909), (-53647), (10441), (-7338)], ![(-964), (10441), (35321),
      (-7927)], ![(-28), (-7338), (-7927), (-2418)]], ![![(-5674), (5446), (3113), (-591)],
      ![(5446), (35277), (1968), (8470)], ![(3113), (1968), (53244), (-10594)], ![(-591), (8470),
      (-10594), (-4931)]], ![![(-5482), (-10264), (-7507), (3184)], ![(-10264), (-1029), (-20435),
      (-4924)], ![(-7507), (-20435), (1382), (-11815)], ![(3184), (-4924), (-11815), (-1505)]],
      ![![(-762), (7478), (14262), (-3158)], ![(7478), (1737), (-3534), (-15455)], ![(14262),
      (-3534), (-837), (-3802)], ![(-3158), (-15455), (-3802), (-34)]], ![![(-255), (-1693),
      (7112), (21865)], ![(-1693), (-67), (1287), (923)], ![(7112), (1287), (-255), (277)],
      ![(21865), (923), (277), (70)]], ![![(6921), (4349), (-11411), (4497)], ![(4349), (4656),
      (107), (-11287)], ![(-11411), (107), (4901), (7621)], ![(4497), (-11287), (7621), (944)]],
      ![![(-7670), (-10310), (4665), (-2257)], ![(-10310), (792), (-1836), (-2598)], ![(4665),
      (-1836), (5871), (11667)], ![(-2257), (-2598), (11667), (1024)]], ![![(0), (0), (0), (0)],
      ![(0), (0), (0), (0)], ![(0), (0), (0), (0)], ![(0), (0), (0), (0)]]]⟩
  remainder := ![(4551 / 8192), (18203 / 32768), (86049 / 65536), (273301 / 65536), (12087 /
      8192), (96443 / 65536), (17137 / 4096)]

/-- The numbers on the larger ball, up to which the decay reaches the gap of the levels. -/
def shellCertificate : CoreCertificate 4 7 :=
  { coreCertificate with
    halfRe := ![(1963 / 8192), (15703 / 65536), (16955 / 65536), (5911 / 32768), (13865 / 65536),
        (13843 / 65536), (11843 / 65536)]
    halfIm := ![(5809 / 65536), (2905 / 32768), (4589 / 65536), (3529 / 65536), (381 / 8192),
        (381 / 8192), (1765 / 32768)]
    slabModulus := ![(216227 / 262144), (216227 / 262144), (670967 / 1048576), (120297 / 262144),
        (326115 / 524288), (652663 / 1048576), (480697 / 1048576)]
    radiusSq := (77841 / 262144)
    decay := (519 / 1024)
    rate := (14457 / 32768)
    shareLinear := (430967 / 8388608)
    shareCubic := (1671537 / 16777216)
    shareConst := (50939 / 1048576)
    shareQuad := (62277 / 2097152)
    shareQuartic := ![(407701 / 8388608), (815241 / 16777216), (380321 / 4194304),
        (1769489 / 16777216), (372555 / 4194304), (1480183 / 16777216), (891801 / 8388608)]
    shareLength := ![(2669 / 16777216), (2669 / 16777216), (1659 / 8388608), (1 / 16777216),
        (1 / 16777216), (1 / 16777216), (1 / 16777216)]
    rootRate := (25258399 / 16777216) }

/-- The ball of the core lies inside the ellipsoid of the plane certificate; it is the larger ball
that covers the ellipsoid. -/
theorem radiusSq_lt_sq_and_sq_le :
    coreCertificate.radiusSq < ((planeCertificate.radius : ℚ) / 2 ^ 10) ^ 2 ∧
      ((planeCertificate.radius : ℚ) / 2 ^ 10) ^ 2 ≤ shellCertificate.radiusSq := by
  constructor <;> norm_num [coreCertificate, shellCertificate, planeCertificate]

/-- The numbers of the quadratic bound of the potential over the larger ball. -/
def shellForm : PlaneForm 4 7 :=
  { planeForm with
    share := (21 / 128)
    remainder := ![(48435 / 65536), (48431 / 65536), (127325 / 65536), (411063 / 65536),
        (68747 / 32768), (137057 / 65536), (206409 / 32768)] }

theorem coreCertificate_check :
    CoreCertificate.check (D := sumData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

theorem planeForm_check :
    PlaneForm.check (D := sumData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

/-- The tests on the larger ball; those of the forms do not depend on the radius. -/
theorem shellCertificate_check :
    CoreCertificate.check (D := sumData) shellCertificate saddleData planeCertificate.plane =
      true :=
  CoreCertificate.check_resize (D := sumData) coreCertificate_check rfl (by decide +kernel)
    (by decide +kernel)

theorem shellForm_check :
    PlaneForm.check (D := sumData) shellForm shellCertificate saddleData planeCertificate.plane =
      true :=
  PlaneForm.check_resize (D := sumData) planeForm_check rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end VolumeConjecture.ModularityAux.SevenSeven

end
