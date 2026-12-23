/-
The double sum of the knot 6₁ at a cusp: splitting, saddle, certificate and the bound out of range.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.SplitTree
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeDouble
import Canon.VolumeConjecture.Modularity.Proofs.SixOneData
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `6₁` at a cusp

With `r` the root of `r ^ 4 - 3 r ^ 3 + 6 r ^ 2 - 5 r + 2 = 0` near `0.895 - 1.552 i` the
exponentials of the saddle `(x, y)` are `r` and `(r ^ 3 - 2 r ^ 2 + 3 r - 1) / r`.  The level of
the certificate lies between the real values out of range and the value at the saddle.

## Main results

* `VolumeConjecture.ModularityAux.SixOne.isSplittable`
* `VolumeConjecture.ModularityAux.SixOne.saddleBounds`
* `VolumeConjecture.ModularityAux.SixOne.outOfRangeBelow`
-/

noncomputable section

open scoped Real

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SixOne

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sixOneData where
  rootPhase := hasRootPhase_sixOne
  offset_eq j := by fin_cases j <;> rfl
  lin_eq i := by fin_cases i <;> norm_num [sixOneData]

/-- The root `r` and its ball. -/
def saddleRoot : RootData where
  rel := [-2, 5, -6, 3]
  prec := 300
  centre :=
    (1823398532921113069373472679960582143081436539608699884139220333876297775787556800100876675,
      -3162481690431054249910099305738898342481184049193823100534848966998339159543962592635575575)
  radius := 2 ^ 240

/-- The ball holds a root. -/
theorem exists_isRoot : ∃ u, saddleRoot.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 2 where
  root := saddleRoot
  expFrac := ![([0, 1], [1]), ([-1, 3, -2, 1], [0, 1])]
  shift := ![1, 1]
  clear := 2

/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sixOneData = true := by decide +kernel

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 2 where
  region := [(160, 234), (22, 188)]
  argRegion := [(160, 234), (22, 192), (23, 198)]
  core := [(201, 229), (62, 175)]
  saddleRe := [(109213, 109216), (70303, 70307)]
  saddleIm := [(-97362, -97350), (60456, 60468)]
  height := 52429
  level := 537000000
  formLower := 1073741
  pieces := 3
  fuel := 24

/-- The subdivision of the square outside the region. -/
def outsideWords : List ℕ := [
    0x23e3b800fcc0b8cb0cb2c3002bb02b2ec000aacb02b2c00ab2c0acb0000fcc0ab2c0b02cb0cc3ccc00ff0f00,
    0x3c80f8e08e382008f8e08e03e30208f8fc08fc8f0032e323e3020080ff8c30cbc823b00c0fcf08f3c203e380,
    0x3cff00fc0ff20e03e3f0803e]

/-- The subdivision of the core. -/
def concaveWords : List ℕ := [0x288a0a08a20a0a22a0820a20a20a22880]

/-- The subdivision of the region for the lines. -/
def linesWords : List ℕ := [0x286412600a0a280]

/-- The subdivision of the region for the plane. -/
def planeWords : List ℕ := [
    0x823cf0882b2c0acb003c88e20acb02b2c003cccf30f30f33c300e3823882f0b038c8e0b303ccf03cf0cf0f00,
    0xf3c01d104f31c03c8e08e20f208e332c00f3c23c823cf0882b2c0acb00074c70413cf0d30f3077000f3c23c,
    0xc0f33c3cf00f3c3cc3cf0f000f3c3c8f22083f08f208f3c220f3c23cf082080f333c3cccf03ccf03cccf30f3,
    0x3cf0f3cc3cf300f33cf0f3c3c00f33c3cc3cf0f0f3c03ccf30f33cc03cf0f0f3]

/-- The certificate passes its test.  The covers are replayed along
their subdivisions. -/
theorem certificate_check : certificate.check sixOneData = true :=
  BoxCertificate.check_of_parts (by decide +kernel)
    (BoxCertificate.checkConcave_of_replay concaveWords (by decide +kernel))
    (BoxCertificate.checkOutside_of_replay outsideWords (by decide +kernel))
    (BoxCertificate.checkLines_of_replay linesWords (by decide +kernel))
    (BoxCertificate.checkPlane_of_replay planeWords (by decide +kernel))

/-- The boxes hold the saddle. -/
theorem certificate_holdsSaddle : certificate.holdsSaddle saddleData = true := by decide +kernel

/-- The bounds at the saddle. -/
theorem saddleBounds {u : ℂ} (hu : saddleRoot.IsRoot u) :
    sixOneData.SaddleBounds (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im) (certificate.regionSet sixOneData)
      (certificate.coreSet sixOneData) ((certificate.height : ℝ) / 2 ^ 20)
      ((certificate.formLower : ℝ) / (GridTable.unit : ℕ))
      ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  BoxCertificate.saddleBounds certificate_check
    (BoxCertificate.re_mem_of_holdsSaddle saddleData_check certificate_holdsSaddle hu)
    (BoxCertificate.im_mem_of_holdsSaddle certificate_holdsSaddle hu)
    (SaddleData.gradient_eq_zero hu saddleData_check)

/-- The signs of the symbols and the number of indices add up to three. -/
theorem signSum_add : sixOneData.signSum + 2 = 3 := by
  show ∑ j : Fin 3, _ + _ = _
  simp [sixOneData, Fin.sum_univ_three]

/-- The real values out of range are below the level of the certificate. -/
theorem outOfRangeBelow :
    OutOfRangeBelow sixOneData ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  outOfRangeBelow_sixOne (by norm_num [certificate, GridTable.unit])

end VolumeConjecture.ModularityAux.SixOne

end
