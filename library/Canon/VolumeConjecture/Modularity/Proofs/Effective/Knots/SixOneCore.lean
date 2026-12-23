/-
The core of the effective estimate of the sum of 6₁, checked in rational numbers.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.Knots.SixOne
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SixOne

/-!
# The core of `6₁` from the level `256` on

On the ellipsoid of the plane certificate, `(x - x₀) = B w` with `|w|` at most a little above
`205 / 512`, the potential falls by `0.676 |w|² / 2`, and less than `0.113` of the Gaussian main
term is lost.

## Main definitions

* `VolumeConjecture.ModularityAux.SixOne.coreCertificate`, `planeForm`: the numbers.

## Main results

* `coreCertificate_check`, `planeForm_check`: the tests.
-/

noncomputable section

namespace VolumeConjecture.ModularityAux.SixOne

/-- The numbers of the core: `B` the inverse of the norm of the plane certificate, the ball a
little larger than its radius. -/
def coreCertificate : CoreCertificate 2 3 where
  level := 256
  basis := ![![(64 / 257), (576 / 30583)], ![(0), (32 / 119)]]
  value := ![((-525942904175 / 549755813888), (-44062904985 / 68719476736)),
      ((-224993490441 / 549755813888), (-61075318261 / 1099511627776)),
      ((-888946928237 / 1099511627776), (148484924333 / 549755813888))]
  error := ![(1 / 68719476736), (1 / 68719476736), (1 / 68719476736)]
  halfRe := ![(3277 / 32768), (7057 / 65536), (4631 / 32768)]
  halfIm := ![(1601 / 65536), (6105 / 65536), (5719 / 65536)]
  slab := ![(1151 / 16384), (4957 / 65536), (6505 / 65536)]
  slabModulus := ![(24093 / 65536), (984169 / 1048576), (159817 / 262144)]
  radiusSq := (42029 / 262144)
  decay := (693 / 1024)
  rate := (21739 / 32768)
  hessRe := (87295 / 16777216)
  hessIm := (37465 / 8388608)
  quadRe := (7417495 / 16777216)
  quadIm := (4222195 / 16777216)
  cubic := ![![![(10257), (1133)], ![(1133), (-2168)]], ![![(1133), (-2168)], ![(-2168), (-108)]]]
  cubicErr := 1
  shareLinear := (53887 / 2097152)
  shareCubic := (668127 / 16777216)
  shareConst := (68871 / 2097152)
  shareQuad := (230045 / 16777216)
  shareQuartic := ![(351557 / 4194304), (2035 / 262144), (590163 / 16777216)]
  shareLength := ![(1 / 16777216), (1 / 16777216), (499 / 2097152)]
  tail := (199 / 4096)
  tailBound := (75 / 1024)
  rootRate := (5149501 / 4194304)
  rootTail := (19028887 / 4194304)
  rootTailBound := (7749065 / 2097152)
  order := ![10, 10, 10]
  orderBound := ![7, 7, 7]

/-- The numbers of the quadratic bound of the potential over the core. -/
def planeForm : PlaneForm 2 3 where
  share := (3 / 32)
  cubic := ![![![(-24622), (-4131)], ![(-4131), (4768)]], ![![(-4131), (4768)], ![(4768),
      (-4748)]]]
  cubicErr := 2
  quartic := ⟨479770518, 22526, [![![65751, -4749], ![-4749, 8518]], ![![7053, 24153], ![24153,
      -27512]], ![![0, 0], ![0, 0]]]⟩
  remainder := ![(54319 / 8192), (17403 / 65536), (9841 / 8192)]

/-- The core certificate passes its test. -/
theorem coreCertificate_check :
    CoreCertificate.check (D := sixOneData) coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

/-- The bound of the decay passes its test. -/
theorem planeForm_check :
    PlaneForm.check (D := sixOneData) planeForm coreCertificate saddleData planeCertificate.plane =
      true := by
  decide +kernel

end VolumeConjecture.ModularityAux.SixOne

end
