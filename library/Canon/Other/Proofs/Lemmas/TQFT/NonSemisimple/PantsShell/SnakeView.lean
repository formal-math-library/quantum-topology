import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.PicturePushed
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Polar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakeChart
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.StraightDrawing

/-!
# Looking into the cube across the snake

In the middle plane the chart across the snake is lane and height, so read back through it a
vector of the plane of the shell has as coordinates multiples of the imaginary and the real part
of its quotient by the point: a field that is a quarter turn left of a curve stays on its left.

## Main definitions

* `Canon.PantsShell.snakeLevel`, `Canon.PantsShell.snakeInv`, `Canon.PantsShell.inCube`.

## Main results

* `Canon.PantsShell.mfderiv_snakeInv_plane`, `Canon.PantsShell.map_snakeInv_map`
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff Topology

namespace Canon.PantsShell

open Skein (RibbonPicture SpacePicture closedBox)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The level in the cube of a height of its middle. -/
def snakeLevel (w : ℝ) : ℝ := (w - sphereHeight) / (2 * sphereHeight + 1)

theorem strictMono_snakeLevel : StrictMono snakeLevel := fun a b h ↦ by
  unfold snakeLevel
  gcongr
  linarith [sphereHeight_pos]

theorem snakeLevel_mem_iff {w : ℝ} :
    snakeLevel w ∈ Icc (-1 : ℝ) 1 ↔ w ∈ Icc (-sphereHeight - 1) (3 * sphereHeight + 1) := by
  have hW : (0 : ℝ) < 2 * sphereHeight + 1 := by linarith [sphereHeight_pos]
  rw [snakeLevel, mem_Icc, mem_Icc, le_div_iff₀ hW, div_le_iff₀ hW]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem snakeHeight_snakeLevel {w : ℝ} (hw : snakeLevel w ∈ Icc (-1 : ℝ) 1) :
    snakeHeight (snakeLevel w) = w := by
  have hW : (2 * sphereHeight + 1 : ℝ) ≠ 0 := by linarith [sphereHeight_pos]
  rw [snakeHeight_of_abs_le (abs_le.2 hw), snakeLevel, mul_div_cancel₀ _ hW, add_sub_cancel]

theorem snakeLevel_snakeHeight {y : ℝ} (hy : |y| ≤ 1) : snakeLevel (snakeHeight y) = y := by
  have hW : (2 * sphereHeight + 1 : ℝ) ≠ 0 := by linarith [sphereHeight_pos]
  rw [snakeHeight_of_abs_le hy, snakeLevel, add_sub_cancel_left, mul_div_cancel_left₀ _ hW]

/-- A point of the plane of the shell is the image of its place in the middle plane. -/
theorem snakeChart_place {u y : ℝ} :
    snakeChart !₂[1 - u / 4, y, 0] = slicePoint (planePos u (snakeHeight y)) := by
  rw [snakeChart_line]
  ring_nf

/-- The points of the plane in the image of the cube are those of the middle heights. -/
theorem slicePoint_mem_cube_iff {η : ℂ} (h : 0 < η.im) (hu : laneOf η ≤ 8) :
    slicePoint η ∈ snakeChart '' closedBox ↔
      Real.log ‖η‖ ∈ Icc (-sphereHeight - 1) (3 * sphereHeight + 1) := by
  rw [← snakeLevel_mem_iff]
  constructor
  · rintro ⟨z, hz, e⟩
    have hn := congrArg norm e
    rw [norm_snakeChart, norm_slicePoint] at hn
    rw [← hn, Real.log_exp, snakeLevel_snakeHeight (hz 1)]
    exact abs_le.1 (hz 1)
  · intro hw
    refine ⟨!₂[1 - laneOf η / 4, snakeLevel (Real.log ‖η‖), 0], fun i ↦ ?_, ?_⟩
    · have := laneOf_pos h
      fin_cases i
      · simpa [abs_le] using ⟨by linarith, by linarith⟩
      · simpa [abs_le] using hw
      · simp
    · rw [snakeChart_place, snakeHeight_snakeLevel hw, planePos_laneOf h.ne']

/-! ### The inverse -/

/-- The inverse of the chart across the snake. -/
def snakeInv : E3 → E3 := invFun snakeChart

theorem snakeInv_snakeChart (z : E3) : snakeInv (snakeChart z) = z :=
  leftInverse_invFun injective_snakeChart z

theorem snakeChart_snakeInv {p : E3} (hp : p ∈ range snakeChart) :
    snakeChart (snakeInv p) = p :=
  invFun_eq hp

theorem contDiff_snakeChart : ContDiff ℝ ∞ snakeChart := contDiff_chart.comp contDiff_snakeCoords

theorem isOpen_range_snakeChart : IsOpen (range snakeChart) :=
  isPositiveEmbedding_snakeChart.1.isOpen_range

theorem contMDiffAt_snakeInv {p : E3} (hp : p ∈ range snakeChart) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ snakeInv p := by
  obtain ⟨z, rfl⟩ := hp
  have h := (map_nhds_and_contMDiffAt_invFunOn isOpen_univ
    contDiff_snakeChart.contMDiff.contMDiffOn injective_snakeChart.injOn (mem_univ z)
    (isPositiveEmbedding_snakeChart.bijective_mfderiv z)).2
  refine h.congr_of_eventuallyEq (Filter.eventually_of_mem
    (isOpen_range_snakeChart.mem_nhds (mem_range_self z)) ?_)
  rintro _ ⟨v, rfl⟩
  exact (snakeInv_snakeChart v).trans
    (injective_snakeChart.injOn.leftInvOn_invFunOn (mem_univ v)).symm

theorem contMDiffOn_snakeInv : ContMDiffOn (𝓡 3) (𝓡 3) ∞ snakeInv (range snakeChart) :=
  fun _ hp ↦ (contMDiffAt_snakeInv hp).contMDiffWithinAt

theorem mfderiv_snakeInv_apply (z v : E3) :
    mfderiv (𝓡 3) (𝓡 3) snakeInv (snakeChart z) (fderiv ℝ snakeChart z v) = v := by
  have h := mfderiv_comp z ((contMDiffAt_snakeInv (mem_range_self z)).mdifferentiableAt (by simp))
    (contDiff_snakeChart.contMDiff.mdifferentiableAt (by simp))
  rw [show snakeInv ∘ snakeChart = id from funext snakeInv_snakeChart, mfderiv_id,
    mfderiv_eq_fderiv (f := snakeChart)] at h
  exact (DFunLike.congr_fun h v).symm

/-- In the middle plane: a step to the right falls in lane, a step upwards rises along the ray. -/
theorem fderiv_snakeChart_plane (x y a b : ℝ) :
    fderiv ℝ snakeChart !₂[x, y, 0] !₂[a, b, 0] =
      slicePoint (((deriv snakeHeight y * b : ℝ) -
        (8 * a / (1 + (4 - 4 * x) ^ 2) : ℝ) * I) * planePos (4 - 4 * x) (snakeHeight y)) := by
  rw [show (!₂[a, b, 0] : E3) = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 by
      ext i; fin_cases i <;> simp,
    map_add, map_smul, map_smul, fderiv_snakeChart_right, fderiv_snakeChart_vertical,
    snakeChart_line, smul_smul, ← map_smul, ← map_smul, ← map_add]
  congr 1
  simp only [Complex.real_smul]
  push_cast
  ring

/-- A vector of the plane of the shell, read in the cube. -/
theorem mfderiv_snakeInv_plane (x y : ℝ) (ξ : ℂ) :
    mfderiv (𝓡 3) (𝓡 3) snakeInv (snakeChart !₂[x, y, 0]) (slicePoint ξ) =
      (!₂[-((1 + (4 - 4 * x) ^ 2) / 8 * (ξ / planePos (4 - 4 * x) (snakeHeight y)).im),
        (ξ / planePos (4 - 4 * x) (snakeHeight y)).re / deriv snakeHeight y, 0] : E3) := by
  set u := 4 - 4 * x
  set η := planePos u (snakeHeight y) with hη
  have hd := deriv_snakeHeight_pos y
  conv_lhs =>
    rw [show slicePoint ξ = fderiv ℝ snakeChart !₂[x, y, 0]
      !₂[-((1 + u ^ 2) / 8 * (ξ / η).im), (ξ / η).re / deriv snakeHeight y, 0] by
      rw [fderiv_snakeChart_plane, ← hη]
      congr 1
      conv_lhs => rw [← div_mul_cancel₀ ξ (planePos_ne_zero u (snakeHeight y)), ← hη,
        ← re_add_im (ξ / η)]
      congr 1
      have h1 : deriv snakeHeight y * ((ξ / η).re / deriv snakeHeight y) = (ξ / η).re := by
        field_simp
      have h2 : 8 * -((1 + u ^ 2) / 8 * (ξ / η).im) / (1 + u ^ 2) = -(ξ / η).im := by
        field_simp
      rw [h1, h2, ofReal_neg]
      ring]
  exact mfderiv_snakeInv_apply _ _

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- The part of a picture in the cube across the snake, read in the cube. -/
def inCube (P : SpacePicture κ Coupon) : SpacePicture κ Coupon :=
  (P.restrict (snakeChart '' closedBox)).map snakeInv

/-- Read back and pushed again, a picture in the range of the chart is itself. -/
theorem map_snakeInv_map {P : SpacePicture κ Coupon} (hP : P.points ⊆ range snakeChart)
    (hv : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj) :
    ((P.map snakeInv : SpacePicture κ Coupon).map snakeChart : SpacePicture κ Coupon) = P := by
  have hid : (P.map (id : E3 → E3) : SpacePicture κ Coupon) = P := by
    refine Prod.ext ?_ ?_ <;>
      simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id,
        Skein.RibbonPoint.framed, Skein.RibbonPoint.direction, Skein.RibbonPoint.colour]
  refine (RibbonPicture.map_map_of_eventuallyEq hv (fun z hz ↦ ?_)
    (fun z hz ↦ (contMDiffAt_snakeInv (hP hz)).mdifferentiableAt (by simp))
    fun z _ ↦ contDiff_snakeChart.contMDiff.mdifferentiableAt (by simp)).trans hid
  filter_upwards [isOpen_range_snakeChart.mem_nhds (hP hz)] with v hv'
  exact snakeChart_snakeInv hv'

end Canon.PantsShell

end
