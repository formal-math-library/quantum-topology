import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Data

/-!
# The saddle of the double twist sum of `7₂`

With `T` the root of `T ^ 5 + 2 * T ^ 4 - 2 * T ^ 3 - 3 * T ^ 2 + 2 * T - 1 = 0` near
`-1.857040 - 0.196802 i`, the exponentials of the saddle `(n, s, t)` are
`(T ^ 3 + 2 * T ^ 2 - T - 1) / (T ^ 2 + T - 1)`, `(T ^ 2 + T - 1) / T`, `T`; all three logarithms
are moved by `1`.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.exists_isSaddleRoot`
* `VolumeConjecture.Expansion.SevenTwo.saddleData_check`
* `VolumeConjecture.Expansion.SevenTwo.gradient_saddle_eq_zero`
* `VolumeConjecture.Expansion.SevenTwo.re_saddle_mem`, `im_saddle_mem`: boxes around the saddle.
-/

namespace VolumeConjecture.Expansion.SevenTwo

/-- The root `T` and its ball. -/
def saddleRoot : RootData where
  rel := [1, -2, 3, 2, -2]
  prec := 300
  centre :=
    (-3782857470599091180794571571747143749144182901888010399585917016208584259512679612998357063,
      -400892552388606711926313493692883285970044685076632347499314821817499757126158983209902114)
  radius := 2 ^ 245

/-- The exponentials of the saddle and the integers of their logarithms. -/
def saddleData : SaddleData 3 where
  root := saddleRoot
  expFrac := ![([-1, -1, 2, 1], [-1, 1, 1]), ([-1, 1, 1], [0, 1]), ([0, 1], [1])]
  shift := ![1, 1, 1]
  clear := 1

/-- The ball holds a root. -/
theorem exists_isSaddleRoot : ∃ u, saddleRoot.IsRoot u :=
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
def reBox : Fin 3 → ℤ := ![109966, 79358, 67738]

/-- The lower ends of the boxes of the imaginary parts, in units of `2⁻²⁰`. -/
def imBox : Fin 3 → ℤ := ![-115268, 148121, -104237]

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
      Set.Icc ((imBox k : ℝ) / 2 ^ 20) (((imBox k + 17 : ℤ) : ℝ) / 2 ^ 20) := by
  have e : ∀ k, saddleData.checkIm k (imBox k, imBox k + 17) = true := by decide +kernel
  exact SaddleData.im_point_mem hu (e k)

end VolumeConjecture.Expansion.SevenTwo
