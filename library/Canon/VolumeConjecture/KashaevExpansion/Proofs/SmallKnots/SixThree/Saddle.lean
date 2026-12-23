import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Data

/-!
# The saddle of the reduced sum of `6₃`

With `u` the root of `u⁶ - 3 u⁵ + 5 u⁴ - 6 u³ + 5 u² - 2 u + 1 = 0` in the first quadrant with
`re u < 1/2`, the exponentials of the saddle `(a, b, c)` are `u² / (u² - u + 1)²`,
`- u² / (1 - u)` and `u`.

## Main results

* `VolumeConjecture.Expansion.SixThree.exists_isRoot_saddle`
* `VolumeConjecture.Expansion.SixThree.saddleData_check`
* `VolumeConjecture.Expansion.SixThree.gradient_saddle_eq_zero`
* `VolumeConjecture.Expansion.SixThree.re_saddle_mem`, `im_saddle_mem`: boxes around the saddle.
-/

namespace VolumeConjecture.Expansion.SixThree

/-- The root `u` and its ball. -/
def saddleRoot : RootData where
  rel := [-1, 2, -5, 6, -5, 3]
  prec := 300
  centre :=
    (323554846141755521469453953553654970788518055647739437331409675759521022922561266505470195,
      2444733708507928605756977061861985563711028529059600315327493153497453182994245968831254383)
  radius := 2 ^ 256

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 3 where
  root := saddleRoot
  expFrac :=
    ![([0, 0, 1], [1, -2, 3, -2, 1]), ([0, 0, -1], [1, -1]), ([0, 1], [1])]
  shift := ![0, 0, 0]
  clear := 2

/-- The ball holds a root. -/
theorem exists_isRoot_saddle : ∃ u, saddleRoot.IsRoot u :=
  RootData.exists_isRoot (by decide +kernel)


/-- The data pass the test for the potential of the sum. -/
theorem saddleData_check : saddleData.check sumData = true := by decide +kernel

variable {u : ℂ}

/-- The saddle is critical. -/
theorem gradient_saddle_eq_zero (hu : saddleRoot.IsRoot u) (i : Fin 3) :
    sumData.gradient (complexPoint (fun k => (saddleData.point u k).re)
      fun k => (saddleData.point u k).im) i = 0 :=
  SaddleData.gradient_eq_zero hu saddleData_check i

/-- The lower ends of the boxes of the real parts, in units of `2⁻¹⁷`. -/
def reBox : Fin 3 → ℤ := ![20015, 14525, 30023]

/-- The lower ends of the boxes of the imaginary parts, in units of `2⁻²⁰`. -/
def imBox : Fin 3 → ℤ := ![-63798, -6, -31902]

/-- The boxes of the real parts. -/
theorem re_saddle_mem (hu : saddleRoot.IsRoot u) (k : Fin 3) :
    (saddleData.point u k).re ∈
      Set.Icc ((reBox k : ℝ) / 2 ^ 17) (((reBox k + 1 : ℤ) : ℝ) / 2 ^ 17) := by
  have h := SaddleData.re_point_mem hu saddleData_check k
  have e : ∀ k, saddleData.shift k * 2 ^ (argPrecision + 1) +
        (saddleData.root.fracBall (saddleData.expFrac k)).argInterval.1 = reBox k ∧
      saddleData.shift k * 2 ^ (argPrecision + 1) +
        (saddleData.root.fracBall (saddleData.expFrac k)).argInterval.2 = reBox k + 1 := by
    decide +kernel
  rw [(e k).1, (e k).2] at h
  exact h

/-- The boxes of the imaginary parts. -/
theorem im_saddle_mem (hu : saddleRoot.IsRoot u) (k : Fin 3) :
    (saddleData.point u k).im ∈
      Set.Icc ((imBox k : ℝ) / 2 ^ 20) (((imBox k + 13 : ℤ) : ℝ) / 2 ^ 20) := by
  have e : ∀ k, saddleData.checkIm k (imBox k, imBox k + 13) = true := by decide +kernel
  exact SaddleData.im_point_mem hu (e k)

end VolumeConjecture.Expansion.SixThree
