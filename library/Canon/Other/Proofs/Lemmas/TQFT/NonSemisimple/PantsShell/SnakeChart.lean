import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Lanes
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakePicture

/-!
# A cube across the snake

The lanes from zero to eight and, shrunk towards both ends, all heights of the snake make a chart
of space inside its region: left to right the lanes decrease, and on the middle of the cube the
height is affine.

## Main definitions

* `Canon.PantsShell.snakeHeight`, `Canon.PantsShell.snakeChart`, `Canon.PantsShell.snakePlace`.

## Main results

* `Canon.PantsShell.isPositiveEmbedding_snakeChart`, `Canon.PantsShell.snakeChart_mem_inner`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PantsShell

open Canon.Manifold

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height at the level `y` of the cube: affine on `[-1,1]`, increasing onto the heights
strictly between the bottom and the top of the snake. -/
def snakeHeight (y : ℝ) : ℝ :=
  sphereHeight + 16 * (2 * sphereHeight + 1) *
    (collarProfile (y / 16) - collarProfile (-(y / 16)) - y / 16)

theorem snakeHeight_of_abs_le {y : ℝ} (hy : |y| ≤ 1) :
    snakeHeight y = sphereHeight + (2 * sphereHeight + 1) * y := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  rw [snakeHeight, collarProfile_of_le (by linarith), collarProfile_of_le (by linarith)]
  ring

theorem contDiff_snakeHeight : ContDiff ℝ ∞ snakeHeight :=
  contDiff_const.add (contDiff_const.mul
    (((contDiff_collarProfile.comp (contDiff_id.div_const _)).sub
      (contDiff_collarProfile.comp (contDiff_id.div_const _).neg)).sub (contDiff_id.div_const _)))

theorem snakeHeight_mem (y : ℝ) : snakeHeight y ∈ Ioo snakeLow snakeHigh := by
  have hW : (0 : ℝ) < 2 * sphereHeight + 1 := by linarith [sphereHeight_pos]
  suffices h : collarProfile (y / 16) - collarProfile (-(y / 16)) - y / 16 ∈
      Ioo (-(1 / 2) : ℝ) (1 / 2) by
    rw [snakeHeight, snakeLow, snakeHigh]
    constructor <;> nlinarith [h.1, h.2]
  rcases le_total 0 (y / 16) with h | h
  · rw [collarProfile_of_le (s := -(y / 16)) (by linarith)]
    constructor <;> linarith [collarProfile_lt_half (y / 16), collarProfile_nonneg h]
  · rw [collarProfile_of_le (s := y / 16) (by linarith)]
    constructor <;>
      linarith [collarProfile_lt_half (-(y / 16)), collarProfile_nonneg (neg_nonneg.2 h)]

theorem deriv_snakeHeight_pos (y : ℝ) : 0 < deriv snakeHeight y := by
  have hW : (0 : ℝ) < 2 * sphereHeight + 1 := by linarith [sphereHeight_pos]
  have hp := fun s : ℝ ↦ (differentiable_collarProfile s).hasDerivAt
  have hd : HasDerivAt snakeHeight (16 * (2 * sphereHeight + 1) *
      (deriv collarProfile (y / 16) * (1 / 16) - deriv collarProfile (-(y / 16)) * -(1 / 16) -
        1 / 16)) y :=
    (((((hp _).comp y ((hasDerivAt_id' y).div_const 16)).sub
      ((hp _).comp y ((hasDerivAt_id' y).div_const 16).neg)).sub
        ((hasDerivAt_id' y).div_const 16)).const_mul _).const_add _
  rw [hd.deriv]
  have h1 : ∀ s : ℝ, s ≤ 0 → deriv collarProfile s = 1 := fun s hs ↦ by
    have he : collarProfile =ᶠ[nhds s] id := Filter.eventually_of_mem
      (isOpen_Iio.mem_nhds (show s < 1 / 16 by linarith))
      fun t (ht : t < 1 / 16) ↦ collarProfile_of_le ht.le
    rw [he.deriv_eq]
    exact deriv_id _
  refine mul_pos (by positivity) ?_
  rcases le_total (y / 16) 0 with h | h
  · rw [h1 _ h]
    linarith [deriv_collarProfile_pos (-(y / 16))]
  · rw [h1 _ (neg_nonpos.2 h)]
    linarith [deriv_collarProfile_pos (y / 16)]

theorem strictMono_snakeHeight : StrictMono snakeHeight :=
  strictMono_of_deriv_pos deriv_snakeHeight_pos

/-- Lane, height and depth in the shell of a point of the cube: the lane falls from left to
right, and the chart of the shell takes its negative. -/
def snakeCoords (z : E3) : E3 := !₂[4 * z 0 - 4, snakeHeight (z 1), 4 * z 2]

/-- The chart of space across the snake. -/
def snakeChart (z : E3) : E3 := chart (snakeCoords z)

theorem norm_snakeChart (z : E3) : ‖snakeChart z‖ = Real.exp (snakeHeight (z 1)) := by
  rw [snakeChart, norm_chart]
  simp [snakeCoords]

theorem snakeChart_mem_inner (z : E3) : snakeChart z ∈ snakeRegion.inner := by
  obtain ⟨h₁, h₂⟩ := snakeHeight_mem (z 1)
  refine ⟨?_, ?_⟩
  · show snakeChart z ∈ Metric.ball (0 : E3) (Real.exp snakeHigh)
    rw [mem_ball_zero_iff, norm_snakeChart, Real.exp_lt_exp]
    exact h₂
  · simp only [mem_iUnion, not_exists]
    intro i
    show snakeChart z ∉ Metric.closedBall (0 : E3) (Real.exp snakeLow)
    rw [mem_closedBall_zero_iff, norm_snakeChart, Real.exp_le_exp, not_le]
    exact h₁

theorem contDiff_snakeCoords : ContDiff ℝ ∞ snakeCoords := by
  have h := contDiff_snakeHeight.comp
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simp only [snakeCoords]
    simp
    fun_prop
  · exact h
  · simp only [snakeCoords]
    simp
    fun_prop

theorem injective_snakeChart : Injective snakeChart := fun a b h ↦ by
  have h' := injective_chart h
  ext i
  fin_cases i
  · have := congrArg (fun v : E3 ↦ v 0) h'
    simp [snakeCoords] at this
    exact this
  · have := congrArg (fun v : E3 ↦ v 1) h'
    simp [snakeCoords] at this
    exact strictMono_snakeHeight.injective this
  · have := congrArg (fun v : E3 ↦ v 2) h'
    simp [snakeCoords] at this
    exact this

theorem isPositiveEmbedding_snakeChart :
    Skein.IsPositiveEmbedding (standardOrientation 3) snakeChart := by
  have hc : ∀ z : E3, HasFDerivAt snakeCoords
      ((4 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        deriv snakeHeight (z 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        (4 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      z := fun z ↦ by
    have hz : ∀ i : Fin 3, HasFDerivAt (fun v : E3 ↦ v i)
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) z := fun i ↦
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
    have hh := ((contDiff_snakeHeight.differentiable (by simp) (z 1)).hasDerivAt.comp_hasFDerivAt
      z (hz 1))
    have h := (((((hz 0).const_mul 4).sub_const 4).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (hh.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (((hz 2).const_mul 4).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    refine HasFDerivAt.congr_fderiv (h.congr_of_eventuallyEq (f₁ := snakeCoords)
      (.of_forall fun v ↦ ?_)) ?_
    · ext i
      fin_cases i <;> simp [snakeCoords]
    · ext v i
      fin_cases i <;> simp
  have hp : ∀ z, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      snakeCoords z := fun z ↦ by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [Skein.Closure.differential_eq_fderiv, (hc z).fderiv]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply]
    exact deriv_snakeHeight_pos _
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (contDiff_chart.comp contDiff_snakeCoords).contMDiff injective_snakeChart fun z ↦ ?_
  exact PreservesOrientationAt.comp (g := chart) (o' := standardOrientation 3)
    (Skein.IsPositiveEmbedding.isOrientationPreserving isPositiveEmbedding_chart (snakeCoords z))
    (hp z) (contDiff_chart.contMDiff.mdifferentiableAt (by simp))
    (contDiff_snakeCoords.contMDiff.mdifferentiableAt (by simp))

/-- The places in the cube of the three lanes of a sphere, from left to right. -/
def snakePlace : Fin 3 → ℝ := ![1 - 3 * √3 / 4, 1 - √3 / 4, 1 - √3 / 12]

theorem strictMono_snakePlace : StrictMono snakePlace := by
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  fin_cases i <;> simp [snakePlace] <;> linarith

theorem abs_snakePlace_lt (i : Fin 3) : |snakePlace i| < 1 := by
  obtain ⟨h₁, h₂⟩ := sqrt_three_mem
  rw [abs_lt]
  fin_cases i <;> simp [snakePlace] <;> linarith

end Canon.PantsShell

end
