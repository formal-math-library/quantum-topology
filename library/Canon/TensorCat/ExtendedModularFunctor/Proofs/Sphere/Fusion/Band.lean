/-
The plane of the row over the right ball in a fusion.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.ConeMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.DiscExtension
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Shape
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Separation.Hausdorff

/-!
# The band along the turned strand

In the plane of the row the strand of the right ball comes down from the place `1 / 4` of the
sphere, turns at the height of the cup and goes up at the place `3 / 4`.  A band about it extends
to a homeomorphism of the rectangle `[-1, 1] × [37 / 64, 1]` onto the disc of this plane, affine
on the two horizontal sides.

## Main definitions

* `BordismPresentation.ModularFunctor.slicePoint`: the disc of the plane of the row in the
  coordinates of the cube.
* `BordismPresentation.ModularFunctor.FusionShape.band`: the band.
* `BordismPresentation.ModularFunctor.FusionShape.bandHalf ε`: its half width.

## Main results

* `BordismPresentation.ModularFunctor.FusionShape.exists_planeMap`: the extension.
-/

open scoped ContDiff Topology Real
open Set Filter Function RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The angle of a place of the row on the circle of its plane. -/
def frontAngle (y : ℝ) : ℝ :=
  Real.arctan (y - 1 / 2) - π / 2

theorem strictMono_frontAngle : StrictMono frontAngle := fun _ _ h =>
  sub_lt_sub_right (Real.arctan_strictMono (sub_lt_sub_right h _)) _

theorem continuous_frontAngle : Continuous frontAngle :=
  (Real.continuous_arctan.comp (continuous_id.sub continuous_const)).sub continuous_const

theorem frontAngle_mem (y : ℝ) : frontAngle y ∈ Ioo (-π) 0 := by
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (y - 1 / 2)
  constructor <;> unfold frontAngle <;> linarith

/-- The point of the plane of the row with the place `y` and the height `z`. -/
def slicePoint (y z : ℝ) : ℂ :=
  ⟨(cubeSpace (1 / 2, y, z)).1, (cubeSpace (1 / 2, y, z)).2.1⟩

theorem slicePoint_eq (y z : ℝ) : slicePoint y z = (z : ℂ) * circlePoint (frontAngle y) := by
  have hs : planeScale (turnSpace (1 / 2, y, z)) = (√(1 + (y - 1 / 2) ^ 2))⁻¹ := by
    simp only [planeScale, turnSpace]
    congr 2
    ring
  have hc : Real.cos (frontAngle y) = (y - 1 / 2) / √(1 + (y - 1 / 2) ^ 2) := by
    rw [frontAngle, Real.cos_sub_pi_div_two, Real.sin_arctan]
  have hsn : Real.sin (frontAngle y) = -(1 / √(1 + (y - 1 / 2) ^ 2)) := by
    rw [frontAngle, Real.sin_sub_pi_div_two, Real.cos_arctan]
  rw [circlePoint, Circle.coe_exp]
  apply Complex.ext
  · show (cubeSpace (1 / 2, y, z)).1 = _
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hc, cubeSpace_apply, hs]
    ring
  · show (cubeSpace (1 / 2, y, z)).2.1 = _
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hsn, cubeSpace_apply, hs]
    ring

theorem slicePoint_one (y : ℝ) : slicePoint y 1 = circlePoint (frontAngle y) := by
  simp [slicePoint_eq]

theorem norm_slicePoint {y z : ℝ} (hz : 0 ≤ z) : ‖slicePoint y z‖ = z := by
  rw [slicePoint_eq, norm_mul, norm_circlePoint, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hz]

theorem slicePoint_inj {y y' z z' : ℝ} (hz : 0 < z) (hz' : 0 < z')
    (h : slicePoint y z = slicePoint y' z') : y = y' ∧ z = z' := by
  have h3 : ∀ y z, (cubeSpace (1 / 2, y, z)).2.2 = 0 := fun y z => by
    rw [cubeSpace_apply]
    ring
  have e : cubeSpace (1 / 2, y, z) = cubeSpace (1 / 2, y', z') :=
    Prod.ext (congrArg Complex.re h)
      (Prod.ext (congrArg Complex.im h) ((h3 y z).trans (h3 y' z').symm))
  have e' := congrArg spaceCube e
  rw [spaceCube_cubeSpace hz, spaceCube_cubeSpace hz', Prod.mk.injEq, Prod.mk.injEq] at e'
  exact e'.2

theorem continuous_slicePoint : Continuous fun p : ℝ × ℝ => slicePoint p.1 p.2 := by
  simp only [slicePoint_eq]
  exact (Complex.continuous_ofReal.comp continuous_snd).mul
    (continuous_circlePoint.comp (continuous_frontAngle.comp continuous_fst))

/-- The angles along three sides of the rectangle: over the places from `y₀` to `y₁`, shifted by
`k`, linearly to `y₂`, and over the places on to `y₃`. -/
def loopAngle (y₀ y₁ y₂ y₃ k s : ℝ) : ℝ :=
  frontAngle (y₀ + (y₁ - y₀) * projIcc (0 : ℝ) 1 zero_le_one s) + k +
    (frontAngle y₂ - frontAngle y₁ - k) * projIcc (0 : ℝ) 1 zero_le_one (s - 1) +
      (frontAngle (y₂ + (y₃ - y₂) * projIcc (0 : ℝ) 1 zero_le_one (s - 2)) - frontAngle y₂)

section

variable {y₀ y₁ y₂ y₃ k : ℝ}

theorem loopAngle_first {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) :
    loopAngle y₀ y₁ y₂ y₃ k s = frontAngle (y₀ + (y₁ - y₀) * s) + k := by
  simp [loopAngle, projIcc_of_mem _ h, projIcc_of_le_left _ (sub_nonpos.2 h.2),
    projIcc_of_le_left _ (show s - 2 ≤ 0 by linarith [h.2])]

theorem loopAngle_second {s : ℝ} (h : s ∈ Icc (1 : ℝ) 2) :
    loopAngle y₀ y₁ y₂ y₃ k s =
      frontAngle y₁ + k + (frontAngle y₂ - frontAngle y₁ - k) * (s - 1) := by
  simp [loopAngle, projIcc_of_right_le _ h.1,
    projIcc_of_mem _ (show s - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [h.1], by linarith [h.2]⟩),
    projIcc_of_le_left _ (show s - 2 ≤ 0 by linarith [h.2])]

theorem loopAngle_third {s : ℝ} (h : s ∈ Icc (2 : ℝ) 3) :
    loopAngle y₀ y₁ y₂ y₃ k s = frontAngle (y₂ + (y₃ - y₂) * (s - 2)) := by
  simp [loopAngle, projIcc_of_right_le _ (show (1 : ℝ) ≤ s by linarith [h.1]),
    projIcc_of_right_le _ (show (1 : ℝ) ≤ s - 1 by linarith [h.1]),
    projIcc_of_mem _ (show s - 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [h.1], by linarith [h.2]⟩)]

theorem loopAngle_zero : loopAngle y₀ y₁ y₂ y₃ k 0 = frontAngle y₀ + k := by
  rw [loopAngle_first ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero]

theorem loopAngle_three : loopAngle y₀ y₁ y₂ y₃ k 3 = frontAngle y₃ := by
  rw [loopAngle_third ⟨by norm_num, le_rfl⟩]
  norm_num

theorem continuous_loopAngle : Continuous (loopAngle y₀ y₁ y₂ y₃ k) := by
  have h : Continuous fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hf := continuous_frontAngle
  unfold loopAngle
  fun_prop

theorem strictMonoOn_loopAngle (h₁ : y₀ < y₁) (h₂ : frontAngle y₁ + k < frontAngle y₂)
    (h₃ : y₂ < y₃) : StrictMonoOn (loopAngle y₀ y₁ y₂ y₃ k) (Icc 0 3) := by
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num)]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)]
    refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
    · intro s hs t ht h
      rw [loopAngle_first hs, loopAngle_first ht, add_lt_add_iff_right]
      exact strictMono_frontAngle (by nlinarith)
    · intro s hs t ht h
      rw [loopAngle_second hs, loopAngle_second ht]
      nlinarith
  · intro s hs t ht h
    rw [loopAngle_third hs, loopAngle_third ht]
    exact strictMono_frontAngle (by nlinarith)

theorem strictAntiOn_loopAngle (h₁ : y₁ < y₀) (h₂ : frontAngle y₂ < frontAngle y₁ + k)
    (h₃ : y₃ < y₂) : StrictAntiOn (loopAngle y₀ y₁ y₂ y₃ k) (Icc 0 3) := by
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num)]
  refine StrictAntiOn.union ?_ ?_ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)]
    refine StrictAntiOn.union ?_ ?_ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
    · intro s hs t ht h
      rw [loopAngle_first hs, loopAngle_first ht, add_lt_add_iff_right]
      exact strictMono_frontAngle (by nlinarith)
    · intro s hs t ht h
      rw [loopAngle_second hs, loopAngle_second ht]
      nlinarith
  · intro s hs t ht h
    rw [loopAngle_third hs, loopAngle_third ht]
    exact strictMono_frontAngle (by nlinarith)

end

/-- The parameter of the turned strand over a height of the rectangle. -/
def bandParam (Z : ℝ) : ℝ :=
  16 * (Z - 37 / 64) - 7 + 33 / 4 * smoothStep (75 / 128) (237 / 400) Z

theorem strictMono_bandParam : StrictMono bandParam := fun a b h => by
  have := monotone_smoothStep (show (75 / 128 : ℝ) < 237 / 400 by norm_num) h.le
  simp only [bandParam]
  linarith

theorem contDiff_bandParam : ContDiff ℝ ∞ bandParam :=
  ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const).add
    (contDiff_const.mul (contDiff_smoothStep _ _))

theorem bandParam_of_le {Z : ℝ} (h : Z ≤ 75 / 128) : bandParam Z = 16 * (Z - 37 / 64) - 7 := by
  rw [bandParam, smoothStep_of_le (by norm_num) h]
  ring

theorem bandParam_of_ge {Z : ℝ} (h : 237 / 400 ≤ Z) : bandParam Z = 16 * Z - 8 := by
  rw [bandParam, smoothStep_of_ge (by norm_num) h]
  ring

theorem deriv_bandParam_pos (Z : ℝ) : 0 < deriv bandParam Z := by
  have h1 : HasDerivAt (fun Z : ℝ => 16 * (Z - 37 / 64) - 7) (16 * 1) Z :=
    (((hasDerivAt_id Z).sub_const _).const_mul 16).sub_const 7
  have h2 := ((contDiff_smoothStep (75 / 128) (237 / 400)).differentiable (by simp)
    Z).hasDerivAt.const_mul (33 / 4)
  have h3 := deriv_smoothStep_nonneg (show (75 / 128 : ℝ) < 237 / 400 by norm_num) Z
  have h : HasDerivAt bandParam (16 * 1 +
      33 / 4 * deriv (smoothStep (75 / 128) (237 / 400)) Z) Z := h1.add h2
  rw [h.deriv]
  linarith

/-- Up to `1 / 3` the slope of the step vanishes. -/
theorem deriv_smoothStep_of_le_third {s : ℝ} (h : s ≤ 1 / 3) :
    deriv (smoothStep (1 / 3) (2 / 3)) s = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by
    rw [smoothStep_of_le (by norm_num) h]
    exact smoothStep_nonneg _ _ _)

/-- From `2 / 3` on the slope of the step vanishes. -/
theorem deriv_smoothStep_of_ge_two_thirds {s : ℝ} (h : 2 / 3 ≤ s) :
    deriv (smoothStep (1 / 3) (2 / 3)) s = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => by
    rw [smoothStep_of_ge (by norm_num) h]
    exact smoothStep_le_one _ _ _)

namespace FusionShape

variable (σ : FusionShape)

/-- The radius to which the band widens at the top. -/
def bandTop : ℝ :=
  (1 + σ.core) / 2

theorem bandTop_mem : σ.bandTop ∈ Ioo σ.core 1 := by
  have := σ.core_mem.2
  constructor <;> unfold bandTop <;> linarith

theorem bandTop_bound : 1 / 55 < σ.bandTop := by
  have := σ.core_mem.1
  unfold bandTop
  linarith

/-- The half width in space of the band, from that of the disc to that of the ellipse. -/
def bandWidth (Z : ℝ) : ℝ :=
  σ.right + (σ.wE - σ.right) * smoothStep (75 / 128) (237 / 400) Z

theorem bandWidth_mem (Z : ℝ) : σ.bandWidth Z ∈ Icc σ.right σ.wE := by
  have h0 := smoothStep_nonneg (75 / 128) (237 / 400) Z
  have h1 := smoothStep_le_one (75 / 128) (237 / 400) Z
  have h := σ.right_mem.2
  have h' := σ.wE_mem.1
  constructor <;> simp only [bandWidth] <;> nlinarith

theorem bandWidth_pos (Z : ℝ) : 0 < σ.bandWidth Z :=
  σ.right_mem.1.trans_le (σ.bandWidth_mem Z).1

theorem bandWidth_of_le {Z : ℝ} (h : Z ≤ 75 / 128) : σ.bandWidth Z = σ.right := by
  rw [bandWidth, smoothStep_of_le (by norm_num) h]
  ring

theorem bandWidth_of_ge {Z : ℝ} (h : 237 / 400 ≤ Z) : σ.bandWidth Z = σ.wE := by
  rw [bandWidth, smoothStep_of_ge (by norm_num) h]
  ring

theorem contDiff_bandWidth : ContDiff ℝ ∞ σ.bandWidth :=
  contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

/-- **The band**: the place and height of the point `u` across the strand over the height `Z`. -/
def band (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 4 + smoothStep (1 / 3) (2 / 3) (bandParam p.2) / 2 -
      p.1 * σ.bandWidth p.2 * deriv arcHeight (bandParam p.2),
    1 / 2 + (1 - arcHeight (bandParam p.2)) / 16 -
      p.1 * σ.bandWidth p.2 * (8 * deriv (smoothStep (1 / 3) (2 / 3)) (bandParam p.2)))

theorem band_of_param_le {u Z : ℝ} (h : bandParam Z ≤ 1 / 3) :
    σ.band (u, Z) = (1 / 4 - u * σ.bandWidth Z, 1 / 2 + (1 - bandParam Z) / 16) := by
  simp only [band, smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) h,
    deriv_smoothStep_of_le_third h, arcHeight_of_le h, (hasDerivAt_arcHeight _).deriv]
  ring_nf

theorem band_of_param_ge {u Z : ℝ} (h : 2 / 3 ≤ bandParam Z) :
    σ.band (u, Z) = (3 / 4 + u * σ.bandWidth Z, 1 / 2 + bandParam Z / 16) := by
  simp only [band, smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) h,
    deriv_smoothStep_of_ge_two_thirds h, arcHeight_of_ge h, (hasDerivAt_arcHeight _).deriv]
  ring_nf

/-- At the bottom the band is the product over the place `1 / 4`. -/
theorem band_bottom {u Z : ℝ} (h : Z ≤ 75 / 128) :
    σ.band (u, Z) = (1 / 4 - σ.right * u, 1 - (Z - 37 / 64)) := by
  rw [σ.band_of_param_le (by rw [bandParam_of_le h]; linarith), bandParam_of_le h,
    σ.bandWidth_of_le h]
  ring_nf

/-- At the top the band is the product over the place `3 / 4`. -/
theorem band_top {u Z : ℝ} (h : 237 / 400 ≤ Z) : σ.band (u, Z) = (3 / 4 + σ.wE * u, Z) := by
  rw [σ.band_of_param_ge (by rw [bandParam_of_ge h]; linarith), bandParam_of_ge h,
    σ.bandWidth_of_ge h]
  ring_nf

theorem contDiff_band : ContDiff ℝ ∞ σ.band := by
  have hs := contDiff_bandParam.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (deriv f) := fun hf =>
    (contDiff_infty_iff_deriv.1 hf).2
  have hw := contDiff_fst.mul (σ.contDiff_bandWidth.comp (contDiff_snd (E := ℝ) (F := ℝ)))
  exact ((contDiff_const.add (((contDiff_smoothStep _ _).comp hs).div_const 2)).sub
      (hw.mul ((hd contDiff_arcHeight).comp hs))).prodMk
    ((contDiff_const.add ((contDiff_const.sub (contDiff_arcHeight.comp hs)).div_const 16)).sub
      (hw.mul (contDiff_const.mul ((hd (contDiff_smoothStep _ _)).comp hs))))

/-- Along the strand the derivative of the band is invertible. -/
theorem exists_hasStrictFDerivAt_band (Z : ℝ) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasStrictFDerivAt σ.band (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) ((0 : ℝ), Z) := by
  have hstrict := σ.contDiff_band.contDiffAt.hasStrictFDerivAt (x := ((0 : ℝ), Z))
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  set f' := fderiv ℝ σ.band ((0 : ℝ), Z)
  set a := σ.bandWidth Z
  set s := bandParam Z
  set S' := deriv (smoothStep (1 / 3) (2 / 3)) s
  set g' := deriv arcHeight s
  set d := deriv bandParam Z
  have hu : f' (1, 0) = (-(a * g'), -(a * (8 * S'))) := by
    have h1 : HasDerivAt (fun u : ℝ => (u, Z)) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
    refine (hstrict.hasFDerivAt.comp_hasDerivAt 0 h1).unique ?_
    have hl : ∀ c x y : ℝ, HasDerivAt (fun u : ℝ => c - u * x * y) (-(x * y)) 0 := fun c x y => by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const x).mul_const y).const_sub c
    exact (hl (1 / 4 + smoothStep (1 / 3) (2 / 3) s / 2) a g').prodMk
      (hl (1 / 2 + (1 - arcHeight s) / 16) a (8 * S'))
  have hZ : f' (0, 1) = (S' * d / 2, -(g' * d) / 16) := by
    have h1 : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) Z :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id Z)
    refine (hstrict.hasFDerivAt.comp_hasDerivAt Z h1).unique ?_
    have hp : HasDerivAt bandParam d Z :=
      (contDiff_bandParam.differentiable (by simp) Z).hasDerivAt
    have hS : HasDerivAt (smoothStep (1 / 3) (2 / 3)) S' s :=
      ((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt
    have hA : HasDerivAt arcHeight g' s :=
      (contDiff_arcHeight.differentiable (by simp) s).hasDerivAt
    rw [show σ.band ∘ (fun t : ℝ => ((0 : ℝ), t)) = fun t =>
        (1 / 4 + smoothStep (1 / 3) (2 / 3) (bandParam t) / 2,
          1 / 2 + (1 - arcHeight (bandParam t)) / 16) by
      funext t
      simp [band]]
    exact HasDerivAt.prodMk (((hS.comp Z hp).div_const 2).const_add (1 / 4))
      ((((hA.comp Z hp).const_sub 1).div_const 16).const_add (1 / 2))
  have hne : g' ≠ 0 ∨ S' ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    have e : g' = 1 - 2 * smoothStep (1 / 3) (2 / 3) s - (2 * s - 1) * S' :=
      (hasDerivAt_arcHeight s).deriv
    rcases lt_trichotomy s (1 / 2) with hs | hs | hs
    · exact (deriv_arcHeight_pos hs).ne' h.1
    · exact (deriv_smoothStep_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
        (show s ∈ Ioo (1 / 3 : ℝ) (2 / 3) by rw [hs]; constructor <;> norm_num)).ne' h.2
    · exact (deriv_arcHeight_neg hs).ne h.1
  have hdet : 0 < g' ^ 2 / 16 + 4 * S' ^ 2 := by
    rcases hne with h | h <;> positivity
  have hinj : Injective f' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    have hxy : f' (x, y) = x • f' (1, 0) + y • f' (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hxy, hu, hZ] at h
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    have hy : y * d * (g' ^ 2 / 16 + 4 * S' ^ 2) = 0 := by linear_combination 8 * S' * h1 - g' * h2
    have hy0 : y = 0 := by
      rcases mul_eq_zero.1 hy with h | h
      · exact (mul_eq_zero.1 h).resolve_right (deriv_bandParam_pos Z).ne'
      · exact absurd h hdet.ne'
    subst hy0
    have hx : x * a * (g' ^ 2 / 16 + 4 * S' ^ 2) = 0 := by
      linear_combination -(g' / 16) * h1 - S' / 2 * h2
    rcases mul_eq_zero.1 hx with h | h
    · rw [(mul_eq_zero.1 h).resolve_right (σ.bandWidth_pos Z).ne']
      rfl
    · exact absurd h hdet.ne'
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo f'.toLinearMap hinj).toContinuousLinearEquiv
  have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = f' := ContinuousLinearMap.ext fun _ => rfl
  exact ⟨e, he ▸ hstrict⟩

/-- Near the strand the band is injective. -/
theorem band_locally_injOn (Z : ℝ) :
    ∃ W ∈ 𝓝 ((0 : ℝ), Z), InjOn σ.band W := by
  obtain ⟨e, h'⟩ := σ.exists_hasStrictFDerivAt_band Z
  exact ⟨(h'.toOpenPartialHomeomorph σ.band).source,
    (h'.toOpenPartialHomeomorph σ.band).open_source.mem_nhds h'.mem_toOpenPartialHomeomorph_source,
    (h'.toOpenPartialHomeomorph σ.band).injOn⟩

/-- The half width of the band: `1 / 55` at the bottom, `ε` along the turn, wide at the top. -/
def bandHalf (ε Z : ℝ) : ℝ :=
  ε + (1 / 55 - ε) * (1 - smoothStep (117 / 200) (75 / 128) Z) +
    (σ.bandTop - ε) * smoothStep (19 / 32) (301 / 500) Z

variable {ε : ℝ}

theorem bandHalf_of_bottom {Z : ℝ} (h : Z ≤ 117 / 200) : σ.bandHalf ε Z = 1 / 55 := by
  rw [bandHalf, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
  ring

theorem bandHalf_of_middle {Z : ℝ} (h : Z ∈ Icc (75 / 128 : ℝ) (19 / 32)) :
    σ.bandHalf ε Z = ε := by
  rw [bandHalf, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

theorem bandHalf_of_top {Z : ℝ} (h : 301 / 500 ≤ Z) : σ.bandHalf ε Z = σ.bandTop := by
  rw [bandHalf, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
  ring

theorem continuous_bandHalf : Continuous (σ.bandHalf ε) :=
  (continuous_const.add (continuous_const.mul (continuous_const.sub
    (contDiff_smoothStep _ _).continuous))).add
    (continuous_const.mul (contDiff_smoothStep _ _).continuous)

theorem bandHalf_mem (hε : ε ∈ Ioc (0 : ℝ) (1 / 55)) (Z : ℝ) :
    σ.bandHalf ε Z ∈ Ioc (0 : ℝ) σ.bandTop := by
  have ht := σ.bandTop_bound
  have a0 := smoothStep_nonneg (117 / 200) (75 / 128) Z
  have a1 := smoothStep_le_one (117 / 200) (75 / 128) Z
  have b0 := smoothStep_nonneg (19 / 32) (301 / 500) Z
  have b1 := smoothStep_le_one (19 / 32) (301 / 500) Z
  rcases le_total Z (19 / 32) with h | h
  · rw [bandHalf, smoothStep_of_le (show (19 / 32 : ℝ) < 301 / 500 by norm_num) h]
    constructor <;> nlinarith [hε.1, hε.2]
  · rw [bandHalf, smoothStep_of_ge (show (117 / 200 : ℝ) < 75 / 128 by norm_num) (by linarith)]
    constructor <;> nlinarith [hε.1, hε.2]

/-- Where the parameter is outside the turn the band is injective across the whole rectangle. -/
theorem band_injOn_straight :
    InjOn σ.band {p | |p.1| ≤ 1 ∧ (bandParam p.2 ≤ 1 / 3 ∨ 2 / 3 ≤ bandParam p.2)} := by
  rintro ⟨u, Z⟩ ⟨hu, hp⟩ ⟨u', Z'⟩ ⟨hu', hp'⟩ h
  have hb : ∀ {u Z : ℝ}, |u| ≤ 1 → |u * σ.bandWidth Z| < 1 / 4 := fun {u Z} hu => by
    rw [abs_mul, abs_of_pos (σ.bandWidth_pos Z)]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (σ.bandWidth_pos Z).le hu) ?_
    exact lt_of_le_of_lt (σ.bandWidth_mem Z).2 σ.wE_mem.2
  have h1 := abs_lt.1 (hb (Z := Z) hu)
  have h2 := abs_lt.1 (hb (Z := Z') hu')
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · rw [σ.band_of_param_le hp, σ.band_of_param_le hp', Prod.mk.injEq] at h
    obtain rfl : Z = Z' := strictMono_bandParam.injective (by linarith [h.2])
    obtain rfl : u = u' := mul_right_cancel₀ (σ.bandWidth_pos Z).ne' (by linarith [h.1])
    rfl
  · rw [σ.band_of_param_le hp, σ.band_of_param_ge hp', Prod.mk.injEq] at h
    linarith [h.1]
  · rw [σ.band_of_param_ge hp, σ.band_of_param_le hp', Prod.mk.injEq] at h
    linarith [h.1]
  · rw [σ.band_of_param_ge hp, σ.band_of_param_ge hp', Prod.mk.injEq] at h
    obtain rfl : Z = Z' := strictMono_bandParam.injective (by linarith [h.2])
    obtain rfl : u = u' := mul_right_cancel₀ (σ.bandWidth_pos Z).ne' (by linarith [h.1])
    rfl

/-- The height of the band outside the turn. -/
theorem band_height_straight {u Z : ℝ} (h : bandParam Z ≤ 1 / 3 ∨ 2 / 3 ≤ bandParam Z) :
    1 / 2 < (σ.band (u, Z)).2 ∧ (Z ∈ Ioo (37 / 64 : ℝ) 1 → (σ.band (u, Z)).2 < 1) := by
  rcases h with h | h
  · rw [σ.band_of_param_le h]
    refine ⟨by show (1 / 2 : ℝ) < _; linarith, fun hZ => ?_⟩
    have := strictMono_bandParam hZ.1
    rw [bandParam_of_le (show (37 / 64 : ℝ) ≤ 75 / 128 by norm_num)] at this
    show _ < (1 : ℝ)
    linarith
  · rw [σ.band_of_param_ge h]
    refine ⟨by show (1 / 2 : ℝ) < _; linarith, fun hZ => ?_⟩
    have := strictMono_bandParam hZ.2
    rw [bandParam_of_ge (show (237 / 400 : ℝ) ≤ 1 by norm_num)] at this
    show _ < (1 : ℝ)
    linarith

/-- **A width** for which the band is embedded, stays inside the disc and is low along the
turn. -/
theorem exists_bandHalf : ∃ ε ∈ Ioc (0 : ℝ) (1 / 55),
    InjOn σ.band {p | p.2 ∈ Icc (37 / 64 : ℝ) 1 ∧ |p.1| ≤ σ.bandHalf ε p.2} ∧
      (∀ p : ℝ × ℝ, p.2 ∈ Icc (37 / 64 : ℝ) 1 → |p.1| ≤ σ.bandHalf ε p.2 →
        (σ.band p).1 ∈ Ioo (0 : ℝ) 1 ∧ 2 / 5 < (σ.band p).2 ∧
          (p.2 ∈ Ioo (37 / 64 : ℝ) 1 → (σ.band p).2 < 1)) := by
  set K := Icc (37 / 64 : ℝ) 1
  set M := {Z ∈ K | bandParam Z ∈ Icc (1 / 3 : ℝ) (2 / 3)}
  have hKc : IsCompact ({(0 : ℝ)} ×ˢ K) := isCompact_singleton.prod isCompact_Icc
  have hcont := σ.contDiff_band.continuous
  have hK : InjOn σ.band ({(0 : ℝ)} ×ˢ K) := by
    rintro ⟨u, Z⟩ ⟨hu, -⟩ ⟨u', Z'⟩ ⟨hu', -⟩ h
    obtain rfl : u = 0 := hu
    obtain rfl : u' = 0 := hu'
    simp only [band, zero_mul, sub_zero, Prod.mk.injEq, add_right_inj] at h
    have h' : arcHeight (bandParam Z) = arcHeight (bandParam Z') := by linarith [h.2]
    rcases eq_or_eq_one_sub_of_arcHeight_eq h' with e | e
    · rw [strictMono_bandParam.injective e]
    · have hS : smoothStep (1 / 3) (2 / 3) (bandParam Z) =
          smoothStep (1 / 3) (2 / 3) (bandParam Z') := by linarith [h.1]
      rw [e, smoothStep_third_one_sub] at hS
      have hhalf : bandParam Z = 1 / 2 := by
        rcases lt_trichotomy (bandParam Z) (1 / 2) with l | l | l
        · linarith [smoothStep_third_lt_half l]
        · exact l
        · linarith [half_lt_smoothStep_third l]
      rw [strictMono_bandParam.injective (show bandParam Z = bandParam Z' by linarith)]
  obtain ⟨O, hOo, hKO, hO⟩ := hK.exists_isOpen_superset hKc (fun _ _ => hcont.continuousAt)
    (fun p hp => by
      obtain ⟨u, Z⟩ := p
      obtain rfl : u = 0 := hp.1
      exact σ.band_locally_injOn Z)
  set N := σ.band ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (2 / 5 : ℝ) (57 / 100))
  have hMc : IsCompact M :=
    isCompact_Icc.inter_right (isClosed_Icc.preimage contDiff_bandParam.continuous)
  have hMN : {(0 : ℝ)} ×ˢ M ⊆ N := by
    rintro ⟨u, Z⟩ ⟨hu, -, hZ⟩
    obtain rfl : u = 0 := hu
    have h1 := arcHeight_le_half (bandParam Z)
    have h2 : 0 ≤ arcHeight (bandParam Z) :=
      arcHeight_nonneg ⟨by linarith [hZ.1], by linarith [hZ.2]⟩
    have h3 := smoothStep_nonneg (1 / 3) (2 / 3) (bandParam Z)
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) (bandParam Z)
    show _ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (2 / 5 : ℝ) (57 / 100)
    simp only [band, zero_mul, sub_zero]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨U₁, V₁, hU₁, -, h0₁, hV₁, hsub₁⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hOo hKO
  obtain ⟨U₂, V₂, hU₂, -, h0₂, hV₂, hsub₂⟩ := generalized_tube_lemma isCompact_singleton hMc
    ((isOpen_Ioo.prod isOpen_Ioo).preimage hcont) hMN
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hU₁.mem_nhds (singleton_subset_iff.1 h0₁)) (hU₂.mem_nhds (singleton_subset_iff.1 h0₂)))
  refine ⟨min (δ / 2) (1 / 55), ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩, ?_⟩
  set ε := min (δ / 2) (1 / 55) with hεdef
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 55) := ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩
  have hthin : ∀ {u Z : ℝ}, Z ∈ K → |u| ≤ ε → (u, Z) ∈ O ∧
      (bandParam Z ∈ Icc (1 / 3 : ℝ) (2 / 3) → (u, Z) ∈ N) := fun {u Z} hZ hu => by
    have hm := hball (show u ∈ Metric.ball (0 : ℝ) δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hu hεδ)
    exact ⟨hsub₁ ⟨hm.1, hV₁ hZ⟩, fun h => hsub₂ ⟨hm.2, hV₂ ⟨hZ, h⟩⟩⟩
  have hmid : ∀ {u Z : ℝ}, Z ∈ K → |u| ≤ σ.bandHalf ε Z →
      ¬(bandParam Z ≤ 1 / 3 ∨ 2 / 3 ≤ bandParam Z) → |u| ≤ ε ∧ (u, Z) ∈ N := by
    intro u Z hZ hu h
    rw [not_or, not_le, not_le] at h
    have hl : 75 / 128 ≤ Z := by
      by_contra hc
      rw [bandParam_of_le (le_of_not_ge hc)] at h
      linarith [h.1]
    have hr : Z ≤ 19 / 32 := by
      by_contra hc
      rw [bandParam_of_ge (by linarith)] at h
      linarith [h.2]
    rw [σ.bandHalf_of_middle ⟨hl, hr⟩] at hu
    exact ⟨hu, (hthin hZ hu).2 ⟨h.1.le, h.2.le⟩⟩
  have hwide : ∀ {u Z : ℝ}, Z ∈ K → |u| ≤ σ.bandHalf ε Z → ¬|u| ≤ ε →
      (bandParam Z ≤ 1 / 3 ∨ 2 / 3 ≤ bandParam Z) ∧ 57 / 100 < (σ.band (u, Z)).2 := by
    intro u Z hZ hu h
    rcases le_or_gt Z (75 / 128) with hl | hl
    · rw [σ.band_bottom hl, bandParam_of_le hl]
      exact ⟨Or.inl (by linarith), by show _ < (1 : ℝ) - _; linarith⟩
    · have hr : 19 / 32 ≤ Z := by
        by_contra hc
        rw [σ.bandHalf_of_middle ⟨hl.le, (le_of_not_ge hc)⟩] at hu
        exact h hu
      rw [σ.band_top (by linarith), bandParam_of_ge (by linarith)]
      exact ⟨Or.inr (by linarith), by show _ < Z; linarith⟩
  have hone : ∀ {u Z : ℝ}, |u| ≤ σ.bandHalf ε Z → |u| ≤ 1 := fun hu =>
    hu.trans ((σ.bandHalf_mem hε _).2.trans σ.bandTop_mem.2.le)
  refine ⟨?_, ?_⟩
  · rintro ⟨u, Z⟩ ⟨hZ, hu⟩ ⟨u', Z'⟩ ⟨hZ', hu'⟩ h
    by_cases hs : bandParam Z ≤ 1 / 3 ∨ 2 / 3 ≤ bandParam Z <;>
      by_cases hs' : bandParam Z' ≤ 1 / 3 ∨ 2 / 3 ≤ bandParam Z'
    · exact σ.band_injOn_straight ⟨hone hu, hs⟩ ⟨hone hu', hs'⟩ h
    · obtain ⟨hv', hN⟩ := hmid hZ' hu' hs'
      by_cases hv : |u| ≤ ε
      · exact hO (hthin hZ hv).1 (hthin hZ' hv').1 h
      · have h2 : (σ.band (u', Z')).2 < 57 / 100 := hN.2.2
        linarith [(hwide hZ hu hv).2, congrArg Prod.snd h]
    · obtain ⟨hv, hN⟩ := hmid hZ hu hs
      by_cases hv' : |u'| ≤ ε
      · exact hO (hthin hZ hv).1 (hthin hZ' hv').1 h
      · have h2 : (σ.band (u, Z)).2 < 57 / 100 := hN.2.2
        linarith [(hwide hZ' hu' hv').2, congrArg Prod.snd h]
    · exact hO (hthin hZ (hmid hZ hu hs).1).1 (hthin hZ' (hmid hZ' hu' hs').1).1 h
  · rintro ⟨u, Z⟩ hZ hu
    by_cases hs : bandParam Z ≤ 1 / 3 ∨ 2 / 3 ≤ bandParam Z
    · refine ⟨?_, lt_trans (by norm_num) (σ.band_height_straight hs).1,
        (σ.band_height_straight hs).2⟩
      obtain ⟨hu1, hu2⟩ := abs_le.1 (hone hu)
      have hw := σ.bandWidth_mem Z
      have hw' := σ.wE_mem.2
      have hp := σ.bandWidth_pos Z
      rcases hs with hs | hs
      · rw [σ.band_of_param_le hs]
        exact ⟨by nlinarith [hw.2], by nlinarith [hw.2]⟩
      · rw [σ.band_of_param_ge hs]
        exact ⟨by nlinarith [hw.2], by nlinarith [hw.2]⟩
    · obtain ⟨-, h1, h2, h3⟩ := hmid hZ hu hs
      exact ⟨h1, h2, fun _ => lt_trans h3 (by norm_num)⟩

/-- The rectangle. -/
def planeBox : Set ℂ :=
  Icc (-1) 1 ×ℂ Icc (37 / 64) 1

/-- A homeomorphism of the rectangle onto the disc of the plane of the row along the band. -/
structure PlaneMap where
  /-- The half width along the turn. -/
  eps : ℝ
  /-- The map. -/
  toFun : ℂ → ℂ
  eps_mem : eps ∈ Ioc (0 : ℝ) (1 / 55)
  continuousOn : ContinuousOn toFun planeBox
  injOn : InjOn toFun planeBox
  image : toFun '' planeBox = Metric.closedBall 0 1
  eq_band : ∀ u Z, Z ∈ Icc (37 / 64 : ℝ) 1 → |u| ≤ σ.bandHalf eps Z →
    toFun ⟨u, Z⟩ = slicePoint (σ.band (u, Z)).1 (σ.band (u, Z)).2
  band_mem : ∀ u Z, Z ∈ Icc (37 / 64 : ℝ) 1 → |u| ≤ σ.bandHalf eps Z →
    (σ.band (u, Z)).1 ∈ Ioo (0 : ℝ) 1 ∧ 2 / 5 < (σ.band (u, Z)).2 ∧ (σ.band (u, Z)).2 ≤ 1
  eq_bottom : ∀ u ∈ Icc (-1 : ℝ) 1, toFun ⟨u, 37 / 64⟩ = slicePoint (1 / 4 - σ.right * u) 1
  eq_top : ∀ u ∈ Icc (-1 : ℝ) 1, toFun ⟨u, 1⟩ = slicePoint (3 / 4 + σ.wE * u) 1
  norm_lt_iff : ∀ c ∈ planeBox,
    ‖toFun c‖ < 1 ↔ c.re ∈ Ioo (-1 : ℝ) 1 ∧ c.im ∈ Ioo (37 / 64 : ℝ) 1

/-- **The plane of the row over the right ball.** The band extends to a homeomorphism of the
rectangle onto the disc which is affine on the horizontal sides. -/
theorem exists_planeMap : Nonempty σ.PlaneMap := by
  obtain ⟨ε, hε, hinj, hheight⟩ := σ.exists_bandHalf
  obtain ⟨hT₀, hT₁⟩ := σ.bandTop_mem
  obtain ⟨hr, hr'⟩ := σ.right_mem
  obtain ⟨hw, hw'⟩ := σ.wE_mem
  have hw0 := σ.wE_pos
  have hc0 := σ.core_pos
  set a : ℝ := 37 / 64
  set h := σ.bandHalf ε with hdef
  have hhm := σ.bandHalf_mem hε
  have ha : h a = 1 / 55 := σ.bandHalf_of_bottom (by norm_num [a])
  have hb : h 1 = σ.bandTop := σ.bandHalf_of_top (by norm_num)
  set Q : ℂ → ℂ := fun c =>
    slicePoint (σ.band (2 * c.re * h c.im, c.im)).1 (σ.band (2 * c.re * h c.im, c.im)).2 with hQdef
  have hQc : Continuous Q :=
    continuous_slicePoint.comp (σ.contDiff_band.continuous.comp
      (((continuous_const.mul Complex.continuous_re).mul
        (σ.continuous_bandHalf.comp Complex.continuous_im)).prodMk Complex.continuous_im))
  have hQbox : ∀ c ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc a 1, |2 * c.re * h c.im| ≤ h c.im := by
    rintro c ⟨hc, -⟩
    rw [abs_mul, abs_of_pos (hhm _).1]
    refine mul_le_of_le_one_left (hhm _).1.le (abs_le.2 ⟨?_, ?_⟩) <;> linarith [hc.1, hc.2]
  have hQi : InjOn Q (Icc (-(1 / 2)) (1 / 2) ×ℂ Icc a 1) := by
    intro c hc d hd e
    obtain ⟨e1, e2⟩ := slicePoint_inj
      (lt_trans (by norm_num) (hheight (_, c.im) hc.2 (hQbox c hc)).2.1)
      (lt_trans (by norm_num) (hheight (_, d.im) hd.2 (hQbox d hd)).2.1) e
    have e3 := hinj (x₁ := (_, c.im)) ⟨hc.2, hQbox c hc⟩ (x₂ := (_, d.im)) ⟨hd.2, hQbox d hd⟩
      (Prod.ext e1 e2)
    simp only [Prod.mk.injEq] at e3
    refine Complex.ext ?_ e3.2
    rw [e3.2] at e3
    have := mul_right_cancel₀ (hhm d.im).1.ne' e3.1
    linarith
  have hlo : ∀ v, Q ⟨v, a⟩ = circlePoint (frontAngle (1 / 4 - σ.right * (2 * v * (1 / 55)))) := by
    intro v
    simp only [hQdef, ha]
    rw [σ.band_bottom (by norm_num [a])]
    norm_num [a, slicePoint_one]
  have hhi : ∀ v, Q ⟨v, 1⟩ = circlePoint (frontAngle (3 / 4 + σ.wE * (2 * v * σ.bandTop))) := by
    intro v
    simp only [hQdef, hb]
    rw [σ.band_top (by norm_num)]
    norm_num [slicePoint_one]
  -- the angles along the outer sides
  set θL := loopAngle (1 / 4 + σ.right * (1 / 55)) (1 / 4 + σ.right) (3 / 4 - σ.wE)
    (3 / 4 - σ.wE * σ.bandTop) 0
  set θR := loopAngle (1 / 4 - σ.right * (1 / 55)) (1 / 4 - σ.right) (3 / 4 + σ.wE)
    (3 / 4 + σ.wE * σ.bandTop) (2 * π)
  have hL0 : θL 0 = frontAngle (1 / 4 + σ.right * (1 / 55)) := loopAngle_zero.trans (add_zero _)
  have hL3 : θL 3 = frontAngle (3 / 4 - σ.wE * σ.bandTop) := loopAngle_three
  have hR0 : θR 0 = frontAngle (1 / 4 - σ.right * (1 / 55)) + 2 * π := loopAngle_zero
  have hR3 : θR 3 = frontAngle (3 / 4 + σ.wE * σ.bandTop) := loopAngle_three
  have himage : ∀ (f : ℝ → ℝ), Continuous f → ∀ {p q : ℝ}, p ≤ q → MonotoneOn f (Icc p q) →
      f '' Icc p q = Icc (f p) (f q) := fun f hf {p q} hpq hm =>
    Subset.antisymm (image_subset_iff.2 fun s hs => ⟨hm (left_mem_Icc.2 hpq) hs hs.1,
      hm hs (right_mem_Icc.2 hpq) hs.2⟩) (intermediate_value_Icc hpq hf.continuousOn)
  have htop : (fun v => Q ⟨v, 1⟩) '' Icc (-(1 / 2)) (1 / 2) =
      circlePoint '' Icc (θL 3) (θR 3) := by
    simp only [hhi, hL3, hR3]
    have hwT := mul_pos hw0 (hc0.trans hT₀)
    have him := himage (fun v => frontAngle (3 / 4 + σ.wE * (2 * v * σ.bandTop)))
      (continuous_frontAngle.comp (by fun_prop)) (show (-(1 / 2) : ℝ) ≤ 1 / 2 by norm_num)
      fun p _ q _ hpq => strictMono_frontAngle.monotone (by nlinarith)
    rw [← image_image circlePoint, him]
    ring_nf
  have hbot : (fun v => Q ⟨v, a⟩) '' Icc (-(1 / 2)) (1 / 2) =
      circlePoint '' Icc (θR 0) (θL 0 + 2 * π) := by
    simp only [hlo, hL0, hR0]
    rw [show (fun v => circlePoint (frontAngle (1 / 4 - σ.right * (2 * v * (1 / 55))))) =
        (fun t => circlePoint (t + 2 * π)) ∘
          fun v => frontAngle (1 / 4 - σ.right * (2 * v * (1 / 55))) by
      funext v
      exact (circlePoint_add_two_pi _).symm,
      image_comp]
    have hmon : Antitone fun v => frontAngle (1 / 4 - σ.right * (2 * v * (1 / 55))) :=
      fun p q hpq => strictMono_frontAngle.monotone (by nlinarith [hr])
    rw [show (fun v => frontAngle (1 / 4 - σ.right * (2 * v * (1 / 55)))) ''
        Icc (-(1 / 2)) (1 / 2) = Icc (frontAngle (1 / 4 - σ.right * (1 / 55)))
          (frontAngle (1 / 4 + σ.right * (1 / 55))) by
      refine Subset.antisymm (image_subset_iff.2 fun v hv => ⟨?_, ?_⟩) ?_
      · exact le_of_eq_of_le (by ring_nf) (hmon hv.2)
      · exact le_of_le_of_eq (hmon hv.1) (by ring_nf)
      · refine le_of_eq_of_le ?_ (intermediate_value_Icc' (by norm_num)
          (continuous_frontAngle.comp (by fun_prop)).continuousOn)
        ring_nf]
    rw [← image_image circlePoint (fun t => t + 2 * π), image_add_const_Icc]
  obtain ⟨H, hHc, hHi, hHimg, hHQ, hHL, hHR⟩ := exists_box_disc_of_band (b := 1)
    (show a < 1 by norm_num [a]) hQc.continuousOn hQi (θL := θL) (θR := θR)
    continuous_loopAngle.continuousOn
    (strictMonoOn_loopAngle (by nlinarith) (by
      rw [add_zero]; exact strictMono_frontAngle (by linarith)) (by nlinarith))
    continuous_loopAngle.continuousOn
    (strictAntiOn_loopAngle (by nlinarith) (by
      linarith [(frontAngle_mem (3 / 4 + σ.wE)).2, (frontAngle_mem (1 / 4 - σ.right)).1,
        Real.pi_pos]) (by nlinarith))
    (by rw [hL3, hR3]; exact strictMono_frontAngle (by nlinarith))
    (by rw [hR0, hL0, add_lt_add_iff_right]; exact strictMono_frontAngle (by linarith))
    (by rw [hlo, hL0]; ring_nf)
    (by rw [hhi, hL3]; ring_nf)
    (by rw [hhi, hR3]; ring_nf)
    (by rw [hlo, hR0, circlePoint_add_two_pi]; ring_nf)
    htop hbot
    (fun v hv Z hZ => by
      have hc : (⟨v, Z⟩ : ℂ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc a 1 :=
        ⟨hv, Ioo_subset_Icc_self hZ⟩
      obtain ⟨-, h1, h2⟩ := hheight (2 * v * h Z, Z) hc.2 (hQbox _ hc)
      show ‖slicePoint (σ.band (2 * v * h Z, Z)).1 (σ.band (2 * v * h Z, Z)).2‖ < 1
      rw [norm_slicePoint (by linarith)]
      exact h2 hZ)
  -- straightening the width
  set g : ℂ → ℂ := fun c => ⟨kink (h c.im) (1 / 2) 1 c.re, c.im⟩ with hg
  have hh1 : ∀ Z, h Z < 1 := fun Z => lt_of_le_of_lt (hhm Z).2 hT₁
  have hgc : Continuous g := by
    rw [hg, show (fun c : ℂ => (⟨kink (h c.im) (1 / 2) 1 c.re, c.im⟩ : ℂ)) = fun c : ℂ =>
        ((kink (h c.im) (1 / 2) 1 c.re : ℝ) : ℂ) + (c.im : ℂ) * Complex.I from
      funext fun c => by apply Complex.ext <;> simp]
    exact (Complex.continuous_ofReal.comp ((σ.continuous_bandHalf.comp
      Complex.continuous_im).kink continuous_const Complex.continuous_re (fun c => (hhm _).1)
      fun c => hh1 _)).add ((Complex.continuous_ofReal.comp Complex.continuous_im).mul
        continuous_const)
  have hkr : ∀ (p q : ℝ), 0 < p → 0 < q → p < 1 → q < 1 → ∀ x : ℝ, |x| ≤ 1 →
      |kink p q 1 x| ≤ 1 := fun p q hp hq hp1 hq1 x hx => by
    have := (norm_kink_le_iff hp hq hp1 hq1 x).2 (by rwa [Real.norm_eq_abs])
    rwa [Real.norm_eq_abs] at this
  have hgmaps : g '' (Icc (-1) 1 ×ℂ Icc a 1) = Icc (-1) 1 ×ℂ Icc a 1 := by
    refine Subset.antisymm ?_ fun c hc => ?_
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨abs_le.1 (hkr _ _ (hhm _).1 (by norm_num) (hh1 _) (by norm_num) _
        (abs_le.2 hc.1)), hc.2⟩
    · refine ⟨⟨kink (1 / 2) (h c.im) 1 c.re, c.im⟩,
        ⟨abs_le.1 (hkr _ _ (by norm_num) (hhm _).1 (by norm_num) (hh1 _) _ (abs_le.2 hc.1)),
          hc.2⟩, ?_⟩
      refine Complex.ext ?_ rfl
      exact kink_kink (by norm_num) (hhm _).1 (by norm_num) (hh1 _) _
  have hgi : Injective g := fun c d e => by
    have him : c.im = d.im := (congrArg Complex.im e :)
    refine Complex.ext ?_ him
    have hre : kink (h c.im) (1 / 2) 1 c.re = kink (h d.im) (1 / 2) 1 d.re :=
      (congrArg Complex.re e :)
    rw [← him] at hre
    have := congrArg (kink (1 / 2) (h c.im) 1) hre
    rwa [kink_kink (hhm _).1 (by norm_num) (hh1 _) (by norm_num),
      kink_kink (hhm _).1 (by norm_num) (hh1 _) (by norm_num)] at this
  have hband : ∀ u Z, Z ∈ Icc a 1 → |u| ≤ h Z →
      H (g ⟨u, Z⟩) = slicePoint (σ.band (u, Z)).1 (σ.band (u, Z)).2 := by
    intro u Z hZ hu
    have hk : kink (h Z) (1 / 2) 1 u = 1 / (2 * h Z) * u := by
      rw [kink_of_le (hhm Z).1 (hh1 Z) (by rwa [Real.norm_eq_abs]), smul_eq_mul, div_div]
    have hmem : (⟨1 / (2 * h Z) * u, Z⟩ : ℂ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ×ℂ Icc a 1 := by
      refine ⟨abs_le.1 ?_, hZ⟩
      show |1 / (2 * h Z) * u| ≤ 1 / 2
      rw [abs_mul, abs_of_pos (by have := (hhm Z).1; positivity), div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by linarith [(hhm Z).1])]
      linarith
    rw [show g ⟨u, Z⟩ = ⟨1 / (2 * h Z) * u, Z⟩ from Complex.ext hk rfl, hHQ hmem]
    simp only [hQdef]
    rw [show 2 * (1 / (2 * h Z) * u) * h Z = u by
      have : h Z ≠ 0 := (hhm Z).1.ne'
      field_simp]
  have houter : ∀ {d u : ℝ}, 0 < d → d < 1 → |u| ≤ 1 → d ≤ |u| →
      kink d (1 / 2) 1 u = u / |u| * (1 / 2 + 1 / 2 * ((|u| - d) / (1 - d))) := by
    intro d u hd hd1 hu hdu
    rw [kink, kinkCut_of_ge hd hd1 (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs]),
      Real.norm_eq_abs, smul_eq_mul]
    have hu0 : 0 < |u| := hd.trans_le hdu
    have hd1' : 1 - d ≠ 0 := (sub_pos.2 hd1).ne'
    field_simp
    ring
  have hgm : MapsTo g (Icc (-1) 1 ×ℂ Icc a 1) (Icc (-1) 1 ×ℂ Icc a 1) := fun c hc =>
    hgmaps.subset (mem_image_of_mem g hc)
  have hedge : ∀ u ∈ Icc (-1 : ℝ) 1, H (g ⟨u, a⟩) = slicePoint (1 / 4 - σ.right * u) 1 ∧
      H (g ⟨u, 1⟩) = slicePoint (3 / 4 + σ.wE * u) 1 := by
    refine fun u hu => ⟨?_, ?_⟩
    · rcases le_total |u| (h a) with hua | hua
      · show H (g ⟨u, a⟩) = _
        rw [hband u a (left_mem_Icc.2 (by norm_num [a])) hua, σ.band_bottom (by norm_num [a])]
        norm_num [a]
      · have hu' := abs_le.2 hu
        rw [ha] at hua
        set t := (|u| - 1 / 55) / (1 - 1 / 55) with ht
        have ht0 : t ∈ Icc (0 : ℝ) 1 := by
          constructor <;> rw [ht]
          · exact div_nonneg (by linarith) (by norm_num)
          · rw [div_le_one (by norm_num)]; linarith
        have hk := houter (d := 1 / 55) (by norm_num) (by norm_num) hu' hua
        have hbl : boxLoop a 1 t = ⟨t, a⟩ := boxLoop_of_le_one a 1 ht0.2
        rcases le_total u 0 with hneg | hpos
        · have hu0 : u < 0 := hneg.lt_of_ne (fun e => by norm_num [e] at hua)
          have hg' : g ⟨u, a⟩ = ⟨-(1 + t) / 2, a⟩ := by
            refine Complex.ext ?_ rfl
            show kink (h a) (1 / 2) 1 u = -(1 + t) / 2
            rw [ha, hk, ht, abs_of_neg hu0, show u / -u = -1 by rw [div_neg, div_self hu0.ne]]
            ring
          have := hHL t ⟨ht0.1, ht0.2.trans (by norm_num)⟩
          rw [hbl] at this
          show H (g ⟨u, a⟩) = _
          rw [hg', this, slicePoint_one, show θL t = _ from loopAngle_first ht0, add_zero]
          congr 2
          rw [ht, abs_of_neg hu0]
          ring
        · have hu0 : 0 < u := hpos.lt_of_ne (fun e => by norm_num [← e] at hua)
          have hg' : g ⟨u, a⟩ = ⟨(1 + t) / 2, a⟩ := by
            refine Complex.ext ?_ rfl
            show kink (h a) (1 / 2) 1 u = _
            rw [ha, hk, abs_of_pos hu0, div_self hu0.ne', ht, abs_of_pos hu0]
            ring
          have := hHR t ⟨ht0.1, ht0.2.trans (by norm_num)⟩
          rw [hbl] at this
          show H (g ⟨u, a⟩) = _
          rw [hg', this, slicePoint_one, show θR t = _ from loopAngle_first ht0,
            circlePoint_add_two_pi]
          congr 2
          rw [ht, abs_of_pos hu0]
          ring
    · rcases le_total |u| (h 1) with hua | hua
      · show H (g ⟨u, 1⟩) = _
        rw [hband u 1 (right_mem_Icc.2 (by norm_num [a])) hua, σ.band_top (by norm_num)]
      · have hu' := abs_le.2 hu
        rw [hb] at hua
        set t := (|u| - σ.bandTop) / (1 - σ.bandTop) with ht
        have hden : 0 < 1 - σ.bandTop := sub_pos.2 hT₁
        have ht0 : t ∈ Icc (0 : ℝ) 1 := by
          constructor <;> rw [ht]
          · exact div_nonneg (by linarith) hden.le
          · rw [div_le_one hden]; linarith
        have hk := houter (d := σ.bandTop) (hc0.trans hT₀) hT₁ hu' hua
        have hs : (3 : ℝ) - t ∈ Icc (2 : ℝ) 3 := ⟨by linarith [ht0.2], by linarith [ht0.1]⟩
        have hbl : boxLoop a 1 (3 - t) = ⟨t, 1⟩ := by
          rw [boxLoop_of_two_le a 1 hs.1, sub_sub_cancel]
        rcases le_total u 0 with hneg | hpos
        · have hu0 : u < 0 := hneg.lt_of_ne (fun e => by rw [e, abs_zero] at hua; linarith)
          have hg' : g ⟨u, 1⟩ = ⟨-(1 + t) / 2, 1⟩ := by
            refine Complex.ext ?_ rfl
            show kink (h 1) (1 / 2) 1 u = -(1 + t) / 2
            rw [hb, hk, ht, abs_of_neg hu0, show u / -u = -1 by rw [div_neg, div_self hu0.ne]]
            ring
          have := hHL (3 - t) ⟨by linarith [hs.1], hs.2⟩
          rw [hbl] at this
          show H (g ⟨u, 1⟩) = _
          rw [hg', this, slicePoint_one, show θL (3 - t) = _ from loopAngle_third hs]
          congr 2
          rw [ht, abs_of_neg hu0]
          field_simp
          ring
        · have hu0 : 0 < u := hpos.lt_of_ne (fun e => by rw [← e, abs_zero] at hua; linarith)
          have hg' : g ⟨u, 1⟩ = ⟨(1 + t) / 2, 1⟩ := by
            refine Complex.ext ?_ rfl
            show kink (h 1) (1 / 2) 1 u = _
            rw [hb, hk, abs_of_pos hu0, div_self hu0.ne', ht, abs_of_pos hu0]
            ring
          have := hHR (3 - t) ⟨by linarith [hs.1], hs.2⟩
          rw [hbl] at this
          show H (g ⟨u, 1⟩) = _
          rw [hg', this, slicePoint_one, show θR (3 - t) = _ from loopAngle_third hs]
          congr 2
          rw [ht, abs_of_pos hu0]
          field_simp
          ring
  have hgside : ∀ c : ℂ, (g c).im = c.im ∧ (|c.re| = 1 → (g c).re = c.re) := fun c =>
    ⟨rfl, fun hc => kink_of_ge (by rw [Real.norm_eq_abs, hc])⟩
  have hbd : ∀ c ∈ Icc (-1) 1 ×ℂ Icc a 1, |c.re| = 1 ∨ c.im = a ∨ c.im = 1 →
      ‖H (g c)‖ = 1 := by
    rintro ⟨u, Z⟩ ⟨hu, hZ⟩ (hu' | rfl | rfl)
    · set t := (Z - a) / (1 - a) with ht
      have hden : 0 < 1 - a := by norm_num [a]
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hZ.1) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).2 (sub_le_sub_right hZ.2 a)
      have hs : 1 + t ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
      have hbl : boxLoop a 1 (1 + t) = ⟨1, Z⟩ := by
        refine Complex.ext ?_ ?_ <;> simp only [boxLoop]
        · exact min_eq_left (le_min (by linarith) (by linarith))
        · rw [add_sub_cancel_left, min_eq_right ht1, max_eq_right ht0, ht,
            mul_div_cancel₀ _ hden.ne', add_sub_cancel]
      rcases abs_choice u with hc | hc <;> rw [hu'] at hc
      · have := hHR (1 + t) hs
        rw [hbl] at this
        rw [show g ⟨u, Z⟩ = ⟨(1 + 1) / 2, Z⟩ from
          Complex.ext (((hgside ⟨u, Z⟩).2 hu').trans (by linarith)) rfl, this]
        exact norm_circlePoint _
      · have := hHL (1 + t) hs
        rw [hbl] at this
        rw [show g ⟨u, Z⟩ = ⟨-(1 + 1) / 2, Z⟩ from
          Complex.ext (((hgside ⟨u, Z⟩).2 hu').trans (by linarith)) rfl, this]
        exact norm_circlePoint _
    · rw [(hedge u hu).1, slicePoint_one]
      exact norm_circlePoint _
    · rw [(hedge u hu).2, slicePoint_one]
      exact norm_circlePoint _
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 → ∃ c ∈ Icc (-1) 1 ×ℂ Icc a 1,
      (|c.re| = 1 ∨ c.im = a ∨ c.im = 1) ∧ H (g c) = z := by
    intro z hz
    have key : ∀ d ∈ Icc (-1) 1 ×ℂ Icc a 1, (|d.re| = 1 ∨ d.im = a ∨ d.im = 1) → H d = z →
        ∃ c ∈ Icc (-1) 1 ×ℂ Icc a 1, (|c.re| = 1 ∨ c.im = a ∨ c.im = 1) ∧ H (g c) = z := by
      intro d hd he hHd
      obtain ⟨c, hc, rfl⟩ := hgmaps.symm ▸ hd
      refine ⟨c, hc, ?_, hHd⟩
      rcases he with he | he
      · refine Or.inl (le_antisymm (abs_le.2 hc.1) (le_of_not_gt fun hlt => ?_))
        refine lt_irrefl (1 : ℝ) ?_
        calc (1 : ℝ) = |(g c).re| := he.symm
          _ < 1 := by
            show |kink (h c.im) (1 / 2) 1 c.re| < 1
            refine (hkr _ _ (hhm _).1 (by norm_num) (hh1 _) (by norm_num) _ hlt.le).lt_of_ne
              fun e => ?_
            have := kink_kink (b := 1 / 2) (hhm c.im).1 (by norm_num) (hh1 c.im)
              (by norm_num) c.re
            rw [kink_of_ge (by rw [Real.norm_eq_abs, e])] at this
            rw [this] at e
            linarith
      · exact Or.inr he
    obtain ⟨θ, hθ, rfl⟩ :=
      (circlePoint_image_turn (θL 0)).symm ▸ mem_sphere_zero_iff_norm.2 hz
    have hbox : ∀ s ∈ Icc (0 : ℝ) 3, ∀ σ' : ℝ, |σ'| = 1 →
        (⟨σ' * (1 + (boxLoop a 1 s).re) / 2, (boxLoop a 1 s).im⟩ : ℂ) ∈ Icc (-1) 1 ×ℂ Icc a 1 ∧
          (|σ' * (1 + (boxLoop a 1 s).re) / 2| = 1 ∨ (boxLoop a 1 s).im = a ∨
            (boxLoop a 1 s).im = 1) := by
      intro s hs σ' hσ'
      have hf : boxLoop a 1 s ∈ frontier (unitBox a 1) :=
        (unitBox_facts (show a < 1 by norm_num [a])).2.2.2 ▸
          Or.inl (mem_image_of_mem _ hs)
      obtain ⟨⟨h1, h2⟩, h3⟩ : boxLoop a 1 s ∈ unitBox a 1 :=
        (isCompact_Icc.reProdIm isCompact_Icc).isClosed.frontier_subset hf
      have habs : |σ' * (1 + (boxLoop a 1 s).re) / 2| = (1 + (boxLoop a 1 s).re) / 2 := by
        rw [abs_div, abs_mul, hσ', one_mul, abs_of_nonneg (show 0 ≤ 1 + (boxLoop a 1 s).re by
          linarith), abs_two]
      refine ⟨⟨abs_le.1 (habs.trans_le (by linarith)), h3⟩, ?_⟩
      rw [habs]
      rcases le_or_gt s 1 with hs1 | hs1
      · exact Or.inr (Or.inl (by rw [boxLoop_of_le_one a 1 hs1]))
      rcases le_or_gt s 2 with hs2 | hs2
      · refine Or.inl ?_
        show (1 + min 1 (min s (3 - s))) / 2 = 1
        rw [min_eq_left (le_min hs1.le (by linarith))]
        norm_num
      · exact Or.inr (Or.inr (by rw [boxLoop_of_two_le a 1 hs2.le]))
    have h0 : (0 : ℝ) ≤ 3 := by norm_num
    rcases le_total θ (θL 3) with h3 | h3
    · obtain ⟨s, hs, rfl⟩ :=
        intermediate_value_Icc h0 continuous_loopAngle.continuousOn ⟨hθ.1, h3⟩
      obtain ⟨hd, he⟩ := hbox s hs (-1) (by norm_num)
      exact key _ hd he (by rw [neg_one_mul, hHL s hs])
    rcases le_total θ (θR 3) with h3' | h3'
    · obtain ⟨v, hv, hv'⟩ := htop.symm ▸ mem_image_of_mem circlePoint
        (show θ ∈ Icc (θL 3) (θR 3) from ⟨h3, h3'⟩)
      have hmem : (⟨v, 1⟩ : ℂ) ∈ Icc (-(1 / 2)) (1 / 2) ×ℂ Icc a 1 :=
        ⟨hv, right_mem_Icc.2 (by norm_num [a])⟩
      exact key ⟨v, 1⟩ ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hmem.2⟩ (Or.inr (Or.inr rfl))
        ((hHQ hmem).trans hv')
    rcases le_total θ (θR 0) with h3'' | h3''
    · obtain ⟨s, hs, rfl⟩ :=
        intermediate_value_Icc' h0 continuous_loopAngle.continuousOn ⟨h3', h3''⟩
      obtain ⟨hd, he⟩ := hbox s hs 1 (by norm_num)
      exact key _ hd he (by rw [one_mul, hHR s hs])
    · obtain ⟨v, hv, hv'⟩ := hbot.symm ▸ mem_image_of_mem circlePoint
        (show θ ∈ Icc (θR 0) (θL 0 + 2 * π) from ⟨h3'', hθ.2⟩)
      have hmem : (⟨v, a⟩ : ℂ) ∈ Icc (-(1 / 2)) (1 / 2) ×ℂ Icc a 1 :=
        ⟨hv, left_mem_Icc.2 (by norm_num [a])⟩
      exact key ⟨v, a⟩ ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hmem.2⟩ (Or.inr (Or.inl rfl))
        ((hHQ hmem).trans hv')
  refine ⟨{
    eps := ε
    toFun := H ∘ g
    eps_mem := hε
    continuousOn := hHc.comp hgc.continuousOn hgm
    injOn := hHi.comp hgi.injOn hgm
    image := ((image_comp H g _).trans (congrArg (H '' ·) hgmaps)).trans hHimg
    eq_band := hband
    band_mem := fun u Z hZ hu => ?_
    eq_bottom := fun u hu => (hedge u hu).1
    eq_top := fun u hu => (hedge u hu).2
    norm_lt_iff := fun c hc => ⟨fun hlt => ?_, fun hin => ?_⟩ }⟩
  · obtain ⟨h1, h2, h3⟩ := hheight (u, Z) hZ hu
    refine ⟨h1, h2, ?_⟩
    rcases hZ.1.eq_or_lt with rfl | hl
    · rw [σ.band_bottom (by norm_num [a])]
      norm_num [a]
    rcases hZ.2.eq_or_lt with rfl | hr
    · rw [σ.band_top (by norm_num)]
    · exact (h3 ⟨hl, hr⟩).le
  · have hne : ¬(|c.re| = 1 ∨ c.im = a ∨ c.im = 1) := fun he => hlt.ne (hbd c hc he)
    rw [not_or, not_or] at hne
    exact ⟨abs_lt.1 ((abs_le.2 hc.1).lt_of_ne hne.1), hc.2.1.lt_of_ne (Ne.symm hne.2.1),
      hc.2.2.lt_of_ne hne.2.2⟩
  · have hle : ‖H (g c)‖ ≤ 1 := by
      rw [← mem_closedBall_zero_iff, ← hHimg]
      exact mem_image_of_mem H (hgm hc)
    refine hle.lt_of_ne fun e => ?_
    obtain ⟨d, hd, he, hdc⟩ := hcircle _ e
    obtain rfl := hgi (hHi (hgm hd) (hgm hc) hdc)
    obtain ⟨hu, hl, hr⟩ := hin
    rcases he with he | he | he
    · exact (abs_lt.2 hu).ne he
    · exact hl.ne he.symm
    · exact hr.ne he

end FusionShape

end BordismPresentation.ModularFunctor

end
