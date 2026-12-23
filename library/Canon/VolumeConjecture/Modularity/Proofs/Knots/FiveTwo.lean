/-
The double sum of the knot 5₂ at a cusp: splitting, saddle, certificate and the bound out of range.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.SplitTree
import Canon.VolumeConjecture.Modularity.Proofs.FiveTwoData
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeDouble
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `5₂` at a cusp

With `w` the root of `w ^ 3 - w + 1 = 0` in the first quadrant the exponentials of the saddle
`(t, u)` are `w ^ 2` and `1 - w`.  The level of the certificate is below the value at the saddle
by more than `0.039` and above the real values out of range.

## Main results

* `VolumeConjecture.ModularityAux.FiveTwo.isSplittable`
* `VolumeConjecture.ModularityAux.FiveTwo.saddleBounds`
* `VolumeConjecture.ModularityAux.FiveTwo.outOfRangeBelow`
-/

noncomputable section

open scoped Real

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.FiveTwo

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable fiveTwoData where
  rootPhase := hasRootPhase_fiveTwo
  offset_eq j := by fin_cases j <;> rfl
  lin_eq i := by fin_cases i <;> norm_num [fiveTwoData]

/-- The root `w` and its ball. -/
def saddleRoot : RootData where
  rel := [-1, 1, 0]
  prec := 300
  centre :=
    (1349249068701938608396863286248691405708043787971924240198724138122240621782589487680949443,
      1145383594826708260550834988076060709054941240812919943662087210440461829521290878594592438)
  radius := 2 ^ 240

/-- The ball holds a root. -/
theorem exists_isRoot : ∃ u, saddleRoot.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 2 where
  root := saddleRoot
  expFrac := ![([0, 0, 1], [1]), ([1, -1], [1])]
  shift := ![0, 1]
  clear := 2

/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check fiveTwoData = true := by decide +kernel

/-- The boxes, the height, the level and the bound of the form. -/
def certificate : BoxCertificate 2 where
  region := [(7, 106), (172, 243)]
  argRegion := [(172, 243), (7, 106), (100, 226)]
  core := [(7, 106), (172, 243)]
  saddleRe := [(29365, 29367), (109584, 109586)]
  saddleIm := [(46922, 46934), (70386, 70398)]
  height := 52429
  level := 440000000
  formLower := 1073741
  pieces := 2
  fuel := 24

/-- The subdivision of the square outside the region. -/
def outsideWords : List ℕ := [
    0x3cccfc30cfe3038e0aec08203cfb0c32c8c3038e08e3e323c02bc2c00b2c32cb30c03c0]

/-- The subdivision of the core. -/
def concaveWords : List ℕ := [0x2]

/-- The subdivision of the region for the lines. -/
def linesWords : List ℕ := [0x28a20]

/-- The certificate passes its test.  The covers are replayed along
their subdivisions. -/
theorem certificate_check : certificate.check fiveTwoData = true :=
  BoxCertificate.check_of_parts (by decide +kernel)
    (BoxCertificate.checkConcave_of_replay concaveWords (by decide +kernel))
    (BoxCertificate.checkOutside_of_replay outsideWords (by decide +kernel))
    (BoxCertificate.checkLines_of_replay linesWords (by decide +kernel))
    (by decide +kernel)

/-- The boxes hold the saddle. -/
theorem certificate_holdsSaddle : certificate.holdsSaddle saddleData = true := by decide +kernel

/-- The bounds at the saddle. -/
theorem saddleBounds {u : ℂ} (hu : saddleRoot.IsRoot u) :
    fiveTwoData.SaddleBounds (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im) (certificate.regionSet fiveTwoData)
      (certificate.coreSet fiveTwoData) ((certificate.height : ℝ) / 2 ^ 20)
      ((certificate.formLower : ℝ) / (GridTable.unit : ℕ))
      ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  BoxCertificate.saddleBounds certificate_check
    (BoxCertificate.re_mem_of_holdsSaddle saddleData_check certificate_holdsSaddle hu)
    (BoxCertificate.im_mem_of_holdsSaddle certificate_holdsSaddle hu)
    (SaddleData.gradient_eq_zero hu saddleData_check)

/-- The signs of the symbols and the number of indices add up to three. -/
theorem signSum_add : fiveTwoData.signSum + 2 = 3 := by
  show ∑ j : Fin 3, _ + _ = _
  simp [fiveTwoData, Fin.sum_univ_three]

/-- The real values out of range are below the level of the certificate. -/
theorem outOfRangeBelow :
    OutOfRangeBelow fiveTwoData ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  outOfRangeBelow_fiveTwo (by norm_num [certificate, GridTable.unit])

end VolumeConjecture.ModularityAux.FiveTwo

end
