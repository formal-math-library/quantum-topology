/-
Fibred coordinates of the right ball in a fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Band

/-!
# The ball over the plane of the row

The ball is fibred over the disc of the plane of the row: near the middle of the front by segments
across the plane, and further out by the segments of the hemispheres, lifted.  The cylinder over
the ellipse above the seam is fibred over the rectangle by segments across it.  Along a
homeomorphism of the disc and the rectangle the two fibrations agree, and give a homeomorphism of
the ball onto the cylinder which is the product near the band and on the discs over the two
horizontal sides.

## Main definitions

* `BordismPresentation.ModularFunctor.FusionShape.seamCylinder`: the cylinder.

## Main results

* `BordismPresentation.ModularFunctor.FusionShape.PlaneMap.exists_lens`.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Two maps of a compact set with the same fibres differ by a map that is continuous and
injective on the image. -/
theorem exists_map_of_fibres {A B D : Type*} [TopologicalSpace A] [T2Space A] [Nonempty A]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace D] {K : Set A} (hK : IsCompact K)
    {f : A → B} {g : A → D} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ x ∈ K, ∀ y ∈ K, f x = f y ↔ g x = g y) :
    ∃ G : B → D, ContinuousOn G (f '' K) ∧ InjOn G (f '' K) ∧ ∀ x ∈ K, G (f x) = g x := by
  refine ⟨g ∘ invFunOn f K, continuousOn_iff_isClosed.2 fun t ht => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨u, hu, hut⟩ := continuousOn_iff_isClosed.1 hg t ht
    refine ⟨f '' (K ∩ g ⁻¹' t), ?_, Set.ext fun y => ⟨?_, ?_⟩⟩
    · rw [inter_comm, hut, inter_comm]
      exact ((hK.inter_right hu).image_of_continuousOn (hf.mono inter_subset_left)).isClosed
    · rintro ⟨hy, hyK⟩
      exact ⟨⟨_, ⟨invFunOn_mem hyK, hy⟩, invFunOn_eq hyK⟩, hyK⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hyK⟩
      refine ⟨?_, hyK⟩
      show g (invFunOn f K (f x)) ∈ t
      rwa [(h _ (invFunOn_mem hyK) x hx).1 (invFunOn_eq hyK)]
  · intro y hy y' hy' e
    rw [← invFunOn_eq hy, (h _ (invFunOn_mem hy) _ (invFunOn_mem hy')).2 e, invFunOn_eq hy']
  · exact (h _ (invFunOn_mem ⟨x, hx, rfl⟩) x hx).1 (invFunOn_eq ⟨x, hx, rfl⟩)

/-- The half height of the ellipse over a place. -/
def halfHeight (u : ℝ) : ℝ :=
  √(1 - u ^ 2) / 8

theorem halfHeight_mem (u : ℝ) : halfHeight u ∈ Icc (0 : ℝ) (1 / 8) :=
  ⟨div_nonneg (Real.sqrt_nonneg _) (by norm_num),
    div_le_div_of_nonneg_right (Real.sqrt_le_one.2 (by linarith [sq_nonneg u])) (by norm_num)⟩

theorem halfHeight_pos {u : ℝ} (hu : |u| < 1) : 0 < halfHeight u :=
  div_pos (Real.sqrt_pos.2 (by nlinarith [sq_abs u, abs_nonneg u])) (by norm_num)

theorem halfHeight_of_one {u : ℝ} (hu : |u| = 1) : halfHeight u = 0 := by
  rw [halfHeight, ← sq_abs, hu]
  simp

theorem continuous_halfHeight : Continuous halfHeight :=
  (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).div_const _

/-- The weight over the plane of the row: one on the segment of the row at the height one, less
below, and zero up to the height `1 / 4` and far along the row. -/
def sliceWindow (y z : ℝ) : ℝ :=
  (1 - smoothStep 1 4 ((y - 1 / 2) ^ 2)) * min 1 (max 0 ((4 * z - 1) / 3))

theorem sliceWindow_mem (y z : ℝ) : sliceWindow y z ∈ Icc (0 : ℝ) 1 := by
  have h0 := smoothStep_nonneg 1 4 ((y - 1 / 2) ^ 2)
  have h1 := smoothStep_le_one 1 4 ((y - 1 / 2) ^ 2)
  exact ⟨mul_nonneg (by linarith) (le_min zero_le_one (le_max_left _ _)),
    mul_le_one₀ (by linarith) (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)⟩

theorem sliceWindow_lt_one (y : ℝ) {z : ℝ} (hz : z < 1) : sliceWindow y z < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left (le_min zero_le_one (le_max_left _ _))
    (by linarith [smoothStep_nonneg 1 4 ((y - 1 / 2) ^ 2)]))
    (min_lt_of_right_lt (max_lt zero_lt_one (by linarith)))

theorem sliceWindow_of_top {y : ℝ} (hy : |y - 1 / 2| ≤ 1) : sliceWindow y 1 = 1 := by
  have h : (y - 1 / 2) ^ 2 ≤ 1 := by nlinarith [sq_abs (y - 1 / 2), abs_nonneg (y - 1 / 2)]
  rw [sliceWindow, smoothStep_of_le (by norm_num) h]
  norm_num

theorem sliceWindow_pos {y z : ℝ} (hy : |y - 1 / 2| ≤ 1) (hz : 1 / 4 < z) :
    0 < sliceWindow y z := by
  have h : (y - 1 / 2) ^ 2 ≤ 1 := by nlinarith [sq_abs (y - 1 / 2), abs_nonneg (y - 1 / 2)]
  rw [sliceWindow, smoothStep_of_le (by norm_num) h, sub_zero, one_mul]
  exact lt_min one_pos (lt_max_of_lt_right (by linarith))

theorem sliceWindow_of_low (y : ℝ) {z : ℝ} (hz : z ≤ 1 / 4) : sliceWindow y z = 0 := by
  rw [sliceWindow, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    min_eq_right zero_le_one, mul_zero]

theorem sliceWindow_of_far {y : ℝ} (hy : 2 ≤ |y - 1 / 2|) (z : ℝ) : sliceWindow y z = 0 := by
  rw [sliceWindow, smoothStep_of_ge (by norm_num) (by nlinarith [sq_abs (y - 1 / 2)]), sub_self,
    zero_mul]

theorem continuous_sliceWindow : Continuous fun p : ℝ × ℝ => sliceWindow p.1 p.2 :=
  (continuous_const.sub ((contDiff_smoothStep _ _).continuous.comp
    ((continuous_fst.sub continuous_const).pow 2))).mul
    (continuous_const.min (continuous_const.max
      (((continuous_const.mul continuous_snd).sub continuous_const).div_const _)))

/-- Minus one up to `-1 / 2`, linear, one from `1 / 2`. -/
def innerRamp (t : ℝ) : ℝ :=
  max (-1) (min 1 (2 * t))

/-- Zero on `[-1 / 2, 1 / 2]`, linear outside. -/
def outerRamp (t : ℝ) : ℝ :=
  max 0 (2 * t - 1) - max 0 (-2 * t - 1)

theorem continuous_innerRamp : Continuous innerRamp :=
  continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))

theorem continuous_outerRamp : Continuous outerRamp :=
  (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)).sub
    (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))

theorem monotone_innerRamp : Monotone innerRamp := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem monotone_outerRamp : Monotone outerRamp := fun _ _ h =>
  sub_le_sub (max_le_max le_rfl (by linarith)) (max_le_max le_rfl (by linarith))

theorem innerRamp_mem (t : ℝ) : innerRamp t ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem outerRamp_of_pos {t : ℝ} (h : 0 < outerRamp t) : innerRamp t = 1 := by
  rcases le_or_gt (1 / 2) t with ht | ht
  · rw [innerRamp, min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [outerRamp, max_eq_left (by linarith)] at h
    linarith [le_max_left 0 (-2 * t - 1)]

theorem outerRamp_of_neg {t : ℝ} (h : outerRamp t < 0) : innerRamp t = -1 := by
  rcases le_or_gt t (-(1 / 2)) with ht | ht
  · rw [innerRamp, min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [outerRamp, max_eq_left (a := (0 : ℝ)) (b := -2 * t - 1) (by linarith)] at h
    linarith [le_max_left 0 (2 * t - 1)]

theorem outerRamp_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : outerRamp t ∈ Icc (-1 : ℝ) 1 := by
  have h1 : max 0 (2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith [ht.2])
  have h2 : max 0 (-2 * t - 1) ≤ 1 := max_le zero_le_one (by linarith [ht.1])
  constructor <;> unfold outerRamp <;>
    linarith [le_max_left 0 (2 * t - 1), le_max_left 0 (-2 * t - 1)]

theorem ramps_of_inner {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    innerRamp (c / 2) = c ∧ outerRamp (c / 2) = 0 := by
  constructor
  · rw [innerRamp, mul_div_cancel₀ _ two_ne_zero, min_eq_right hc.2, max_eq_right hc.1]
  · rw [outerRamp, max_eq_left (by linarith [hc.2]), max_eq_left (by linarith [hc.1]), sub_zero]

theorem ramps_of_outer {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ t ∈ Icc (-1 : ℝ) 1, outerRamp t = s := by
  rcases le_or_gt 0 s with h | h
  · refine ⟨(1 + s) / 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
    rw [outerRamp, max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · refine ⟨(s - 1) / 2, ⟨by linarith [hs.1], by linarith⟩, ?_⟩
    rw [outerRamp, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- Moving along the first coordinate of the cube in front. -/
def shiftSpace (v : ℝ × ℝ × ℝ) (d : ℝ) : ℝ × ℝ × ℝ :=
  if v.2.1 < 0 then cubeSpace ((spaceCube v).1 + d, (spaceCube v).2) else v

theorem shiftSpace_zero (v : ℝ × ℝ × ℝ) : shiftSpace v 0 = v := by
  rw [shiftSpace]
  split_ifs with h
  · rw [add_zero, Prod.mk.eta, cubeSpace_spaceCube h]
  · rfl

theorem shiftSpace_cubeSpace {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) (d : ℝ) :
    shiftSpace (cubeSpace p) d = cubeSpace (p.1 + d, p.2) := by
  rw [shiftSpace, if_pos (cubeSpace_front hp), spaceCube_cubeSpace hp]

theorem sqRadius_shiftSpace (v : ℝ × ℝ × ℝ) (d : ℝ) : sqRadius (shiftSpace v d) = sqRadius v := by
  rw [shiftSpace]
  split_ifs with h
  · rw [sqRadius_cubeSpace]
    exact Real.sq_sqrt (sqRadius_nonneg v)
  · rfl

theorem shiftSpace_front (v : ℝ × ℝ × ℝ) (d : ℝ) :
    (shiftSpace v d).2.1 < 0 ↔ v.2.1 < 0 := by
  rw [shiftSpace]
  split_ifs with h
  · exact iff_of_true (cubeSpace_front (spaceCube_height_pos h)) h
  · exact Iff.rfl

/-- The lifted coordinate increases strictly outside the middle segment. -/
theorem lift_inj {H ξ c ξ' c' : ℝ} (hH : H ∈ Icc (0 : ℝ) (1 / 8)) (hc : c ∈ Icc (-1 : ℝ) 1)
    (hc' : c' ∈ Icc (-1 : ℝ) 1) (h₁ : 0 < ξ → c = 1) (h₂ : ξ < 0 → c = -1)
    (h₁' : 0 < ξ' → c' = 1) (h₂' : ξ' < 0 → c' = -1)
    (e : ξ + c * (H * max 0 (1 - 4 * |ξ|)) = ξ' + c' * (H * max 0 (1 - 4 * |ξ'|))) :
    ξ = ξ' ∧ c * H = c' * H := by
  set F : ℝ → ℝ := fun a => a + H * max 0 (1 - 4 * a) with hF
  have hmono : StrictMono F := fun a b hab => by
    simp only [hF]
    rcases le_total (1 - 4 * a) 0 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith)]
      linarith
    · rw [max_eq_right h]
      nlinarith [hH.1, hH.2, mul_le_mul_of_nonneg_left (le_max_right 0 (1 - 4 * b)) hH.1]
  have hval : ∀ a c : ℝ, c ∈ Icc (-1 : ℝ) 1 → (0 < a → c = 1) → (a < 0 → c = -1) →
      (0 < a ∧ a + c * (H * max 0 (1 - 4 * |a|)) = F a) ∨
        (a < 0 ∧ a + c * (H * max 0 (1 - 4 * |a|)) = -F (-a)) ∨
          (a = 0 ∧ a + c * (H * max 0 (1 - 4 * |a|)) = c * F 0) := by
    intro a c _ h₁ h₂
    rcases lt_trichotomy a 0 with h | rfl | h
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      rw [h₂ h, abs_of_neg h, hF]
      ring
    · exact Or.inr (Or.inr ⟨rfl, by simp [hF]⟩)
    · exact Or.inl ⟨h, by rw [h₁ h, abs_of_pos h, hF]; ring⟩
  have h0 : F 0 = H := by simp [hF]
  have hpos : ∀ a, 0 < a → H < F a := fun a ha => h0 ▸ hmono ha
  rcases hval ξ c hc h₁ h₂ with ⟨a, ea⟩ | ⟨a, ea⟩ | ⟨a, ea⟩ <;>
    rcases hval ξ' c' hc' h₁' h₂' with ⟨a', ea'⟩ | ⟨a', ea'⟩ | ⟨a', ea'⟩ <;>
    rw [ea, ea'] at e
  · obtain rfl := hmono.injective e
    exact ⟨rfl, by rw [h₁ a, h₁' a]⟩
  · linarith [hpos ξ a, hpos (-ξ') (neg_pos.2 a'), hH.1]
  · nlinarith [hpos ξ a, h0, hc'.2, hH.1]
  · linarith [hpos (-ξ) (neg_pos.2 a), hpos ξ' a', hH.1]
  · obtain rfl : ξ = ξ' := neg_inj.1 (hmono.injective (neg_inj.1 e))
    exact ⟨rfl, by rw [h₂ a, h₂' a]⟩
  · nlinarith [hpos (-ξ) (neg_pos.2 a), h0, hc'.1, hH.1]
  · nlinarith [hpos ξ' a', h0, hc.2, hH.1]
  · nlinarith [hpos (-ξ') (neg_pos.2 a'), h0, hc.1, hH.1]
  · exact ⟨a.trans a'.symm, by rwa [h0] at e⟩

namespace FusionShape

variable (σ : FusionShape)

/-- The cylinder over the ellipse above the seam. -/
def seamCylinder : Set (ℝ × ℝ × ℝ) :=
  {p | ‖σ.ell p‖ ≤ 1 ∧ p.2.2 ∈ Icc (37 / 64 : ℝ) 1}

/-- The cylinder in the coordinates of the rectangle. -/
theorem mem_seamCylinder_iff {ξ u Z : ℝ} :
    ((1 / 2 + ξ, 3 / 4 + σ.wE * u, Z) : ℝ × ℝ × ℝ) ∈ σ.seamCylinder ↔
      u ∈ Icc (-1 : ℝ) 1 ∧ Z ∈ Icc (37 / 64 : ℝ) 1 ∧ |ξ| ≤ halfHeight u := by
  have he : σ.ell (1 / 2 + ξ, 3 / 4 + σ.wE * u, Z) = ⟨u, -8 * ξ⟩ := by
    apply Complex.ext <;> simp [ell, σ.wE_pos.ne']
  show ‖σ.ell _‖ ≤ 1 ∧ _ ↔ _
  rw [he]
  show √(Complex.normSq ⟨u, -8 * ξ⟩) ≤ 1 ∧ _ ↔ _
  rw [Real.sqrt_le_one, Complex.normSq_mk]
  constructor
  · rintro ⟨h, hZ⟩
    have hu : u ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg ξ]
    refine ⟨abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hu), hZ, ?_⟩
    rw [halfHeight, le_div_iff₀ (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs ξ])
  · rintro ⟨hu, hZ, h⟩
    refine ⟨?_, hZ⟩
    rw [halfHeight, le_div_iff₀ (by norm_num)] at h
    have h' := (Real.le_sqrt (by positivity) (by nlinarith [hu.1, hu.2])).1 h
    nlinarith [sq_abs ξ]

namespace PlaneMap

variable {σ} (Pm : σ.PlaneMap)

/-- The inverse of the map of the plane. -/
def planeInv : ℂ → ℂ :=
  invFunOn Pm.toFun planeBox

theorem isCompact_planeBox : IsCompact planeBox :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem planeInv_mem {p : ℂ} (hp : ‖p‖ ≤ 1) :
    Pm.planeInv p ∈ planeBox ∧ Pm.toFun (Pm.planeInv p) = p := by
  have h : p ∈ Pm.toFun '' planeBox := Pm.image.symm ▸ mem_closedBall_zero_iff.2 hp
  exact ⟨invFunOn_mem h, invFunOn_eq h⟩

theorem planeInv_toFun {c : ℂ} (hc : c ∈ planeBox) : Pm.planeInv (Pm.toFun c) = c :=
  Pm.injOn.leftInvOn_invFunOn hc

theorem continuousOn_planeInv : ContinuousOn Pm.planeInv (Metric.closedBall 0 1) :=
  Pm.image ▸ Jordan.continuousOn_invFunOn isCompact_planeBox Pm.continuousOn Pm.injOn

/-- The length of the half segments in the middle of the front. -/
def planeLift (p : ℝ × ℝ) : ℝ :=
  sliceWindow p.1 p.2 * halfHeight (Pm.planeInv (slicePoint p.1 p.2)).re

theorem planeLift_mem (p : ℝ × ℝ) : Pm.planeLift p ∈ Icc (0 : ℝ) (1 / 8) := by
  obtain ⟨h0, h1⟩ := sliceWindow_mem p.1 p.2
  obtain ⟨k0, k1⟩ := halfHeight_mem (Pm.planeInv (slicePoint p.1 p.2)).re
  exact ⟨mul_nonneg h0 k0, (mul_le_of_le_one_left k0 h1).trans k1⟩

/-- The lift of a point of space. -/
def spaceLift (v : ℝ × ℝ × ℝ) : ℝ :=
  if v.2.1 < 0 then
    Pm.planeLift (spaceCube v).2 * max 0 (1 - 4 * |(spaceCube v).1 - 1 / 2|)
  else 0

/-- The lift of a point of the disc of the plane. -/
def sliceLift (p : ℂ) : ℝ :=
  Pm.spaceLift (p.re, p.im, 0)

theorem spaceCube_slice {p : ℂ} (hp : p.im < 0) :
    (spaceCube (p.re, p.im, 0)).1 = 1 / 2 ∧
      slicePoint (spaceCube (p.re, p.im, 0)).2.1 (spaceCube (p.re, p.im, 0)).2.2 = p ∧
        (spaceCube (p.re, p.im, 0)).2.2 = ‖p‖ := by
  have h1 : (spaceCube (p.re, p.im, 0)).1 = 1 / 2 := by simp [spaceCube]
  have e := cubeSpace_spaceCube (v := (p.re, p.im, 0)) hp
  refine ⟨h1, ?_, ?_⟩
  · rw [slicePoint, show ((1 / 2 : ℝ), (spaceCube (p.re, p.im, 0)).2.1,
      (spaceCube (p.re, p.im, 0)).2.2) = spaceCube (p.re, p.im, 0) from Prod.ext h1.symm rfl, e]
  · show √(sqRadius (p.re, p.im, 0)) = ‖p‖
    rw [Complex.norm_def, Complex.normSq_apply, sqRadius]
    ring_nf

theorem sliceLift_slicePoint {y z : ℝ} (hz : 0 < z) :
    Pm.sliceLift (slicePoint y z) = Pm.planeLift (y, z) := by
  have h3 : (cubeSpace (1 / 2, y, z)).2.2 = 0 := by
    rw [cubeSpace_apply]
    ring
  have e : ((slicePoint y z).re, (slicePoint y z).im, (0 : ℝ)) = cubeSpace (1 / 2, y, z) :=
    Prod.ext rfl (Prod.ext rfl h3.symm)
  rw [sliceLift, e, spaceLift, if_pos (cubeSpace_front (p := (1 / 2, y, z)) hz),
    spaceCube_cubeSpace (p := (1 / 2, y, z)) hz]
  simp

/-- The lift is at most the half height, with equality only on the circle. -/
theorem sliceLift_facts {p : ℂ} (hp : ‖p‖ ≤ 1) :
    Pm.sliceLift p ∈ Icc (0 : ℝ) (halfHeight (Pm.planeInv p).re) ∧
      (‖p‖ < 1 → Pm.sliceLift p < halfHeight (Pm.planeInv p).re) ∧
        (‖p‖ = 1 → Pm.sliceLift p = halfHeight (Pm.planeInv p).re) := by
  obtain ⟨hc, hP⟩ := Pm.planeInv_mem hp
  have hH : ‖p‖ < 1 → 0 < halfHeight (Pm.planeInv p).re := fun h =>
    halfHeight_pos (abs_lt.2 ((Pm.norm_lt_iff _ hc).1 (hP.symm ▸ h)).1)
  by_cases hf : p.im < 0
  · obtain ⟨hx, hs, hz⟩ := spaceCube_slice hf
    have e : Pm.sliceLift p = sliceWindow (spaceCube (p.re, p.im, 0)).2.1 ‖p‖ *
        halfHeight (Pm.planeInv p).re := by
      rw [sliceLift, spaceLift, if_pos (show (p.re, p.im, (0 : ℝ)).2.1 < 0 from hf), planeLift, hs,
        hx, hz]
      simp
    obtain ⟨w0, w1⟩ := sliceWindow_mem (spaceCube (p.re, p.im, 0)).2.1 ‖p‖
    have k0 := (halfHeight_mem (Pm.planeInv p).re).1
    rw [e]
    refine ⟨⟨mul_nonneg w0 k0, mul_le_of_le_one_left k0 w1⟩, fun h => ?_, fun h => ?_⟩
    · exact mul_lt_of_lt_one_left (hH h) (sliceWindow_lt_one _ h)
    · rcases eq_or_lt_of_le (abs_le.2 hc.1) with hu | hu
      · rw [halfHeight_of_one hu, mul_zero]
      · have hnot : ¬((Pm.planeInv p).im ∈ Ioo (37 / 64 : ℝ) 1) := fun h' =>
          ((Pm.norm_lt_iff _ hc).2 ⟨abs_lt.1 hu, h'⟩).ne (hP.symm ▸ h)
        have htop : ∀ y, |y - 1 / 2| ≤ 1 → p = slicePoint y 1 →
            sliceWindow (spaceCube (p.re, p.im, 0)).2.1 ‖p‖ = 1 := by
          intro y hy hpy
          obtain ⟨e1, e2⟩ := slicePoint_inj (spaceCube_height_pos hf) one_pos (hs.trans hpy)
          rw [e1, h, sliceWindow_of_top hy]
        have hw := σ.wE_mem.2
        have hw' := σ.wE_pos
        have hr := σ.right_mem
        obtain ⟨h1, h2⟩ := hc.1
        rcases hc.2.1.eq_or_lt with hZ | hZ
        · rw [htop (1 / 4 - σ.right * (Pm.planeInv p).re) (abs_le.2 ⟨by nlinarith [hr.1, hr.2],
            by nlinarith [hr.1, hr.2]⟩) (hP.symm.trans ?_), one_mul]
          rw [show Pm.planeInv p = ⟨(Pm.planeInv p).re, 37 / 64⟩ from Complex.ext rfl hZ.symm,
            Pm.eq_bottom _ hc.1]
        · have hZ1 : (Pm.planeInv p).im = 1 :=
            le_antisymm hc.2.2 (le_of_not_gt fun h' => hnot ⟨hZ, h'⟩)
          rw [htop (3 / 4 + σ.wE * (Pm.planeInv p).re) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
            (hP.symm.trans ?_), one_mul]
          rw [show Pm.planeInv p = ⟨(Pm.planeInv p).re, 1⟩ from Complex.ext rfl hZ1,
            Pm.eq_top _ hc.1]
  · have e : Pm.sliceLift p = 0 := if_neg hf
    rw [e]
    refine ⟨⟨le_rfl, (halfHeight_mem _).1⟩, hH, fun h => ?_⟩
    rcases eq_or_lt_of_le (abs_le.2 hc.1) with hu | hu
    · rw [halfHeight_of_one hu]
    · have hnot : ¬((Pm.planeInv p).im ∈ Ioo (37 / 64 : ℝ) 1) := fun h' =>
        ((Pm.norm_lt_iff _ hc).2 ⟨abs_lt.1 hu, h'⟩).ne (hP.symm ▸ h)
      have hfr : ∀ y, p ≠ slicePoint y 1 := fun y hpy => hf (by
        rw [hpy]
        exact cubeSpace_front (p := (1 / 2, y, 1)) one_pos)
      rcases hc.2.1.eq_or_lt with hZ | hZ
      · exact absurd (hP.symm.trans (by
          rw [show Pm.planeInv p = ⟨(Pm.planeInv p).re, 37 / 64⟩ from Complex.ext rfl hZ.symm,
            Pm.eq_bottom _ hc.1])) (hfr _)
      · exact absurd (hP.symm.trans (by
          rw [show Pm.planeInv p = ⟨(Pm.planeInv p).re, 1⟩ from Complex.ext rfl
              (le_antisymm hc.2.2 (le_of_not_gt fun h' => hnot ⟨hZ, h'⟩)),
            Pm.eq_top _ hc.1])) (hfr _)

/-- The base point in space of a point of the fibration. -/
def lensBase (q : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1.re, q.1.im, -(outerRamp q.2 * √(1 - ‖q.1‖ ^ 2)))

/-- The fibration of the ball. -/
def lensSource (q : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  shiftSpace (lensBase q) (innerRamp q.2 * Pm.spaceLift (lensBase q))

/-- The fibration of the cylinder. -/
def lensTarget (q : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (innerRamp q.2 * Pm.sliceLift q.1 +
      outerRamp q.2 * (halfHeight (Pm.planeInv q.1).re - Pm.sliceLift q.1)),
    3 / 4 + σ.wE * (Pm.planeInv q.1).re, (Pm.planeInv q.1).im)

/-- The parameters of the fibrations. -/
def lensDomain : Set (ℂ × ℝ) :=
  Metric.closedBall 0 1 ×ˢ Icc (-1) 1

theorem lensBase_mem {q : ℂ × ℝ} (hq : q ∈ lensDomain) : lensBase q ∈ spaceBall 1 := by
  obtain ⟨hp, ht⟩ := hq
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - ‖q.1‖ ^ 2 by
    nlinarith [mem_closedBall_zero_iff.1 hp, norm_nonneg q.1])
  obtain ⟨h1, h2⟩ := outerRamp_mem ht
  show sqRadius _ ≤ 1 ^ 2
  simp only [sqRadius, lensBase, neg_sq, mul_pow, hs]
  have hn : q.1.re ^ 2 + q.1.im ^ 2 = ‖q.1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  nlinarith [mul_le_mul_of_nonneg_right (show outerRamp q.2 ^ 2 ≤ 1 by nlinarith)
    (show (0 : ℝ) ≤ 1 - ‖q.1‖ ^ 2 by nlinarith [mem_closedBall_zero_iff.1 hp, norm_nonneg q.1])]

theorem eq_zero_or_outerRamp (q : ℂ × ℝ) :
    outerRamp q.2 * √(1 - ‖q.1‖ ^ 2) = 0 →
      lensBase q = (q.1.re, q.1.im, 0) := fun h => by
  simp [lensBase, h]

/-- Across the plane in the cube the base point has the side of the outer part. -/
theorem lensBase_side {q : ℂ × ℝ} (hf : (lensBase q).2.1 < 0) :
    (0 < (spaceCube (lensBase q)).1 - 1 / 2 → innerRamp q.2 = 1) ∧
      ((spaceCube (lensBase q)).1 - 1 / 2 < 0 → innerRamp q.2 = -1) := by
  have hf' : q.1.im < 0 := hf
  have e : (spaceCube (lensBase q)).1 - 1 / 2 =
      outerRamp q.2 * √(1 - ‖q.1‖ ^ 2) / -q.1.im := by
    simp [spaceCube, lensBase]
    rw [div_neg, neg_div]
  have hs := Real.sqrt_nonneg (1 - ‖q.1‖ ^ 2)
  rw [e]
  refine ⟨fun h => outerRamp_of_pos ?_, fun h => outerRamp_of_neg ?_⟩
  · by_contra hle
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hs) (by linarith)))
  · by_contra hle
    exact absurd h (not_lt.2 (div_nonneg (mul_nonneg (le_of_not_gt hle) hs) (by linarith)))

theorem continuousOn_planeLift :
    ContinuousOn Pm.planeLift {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} :=
  continuous_sliceWindow.continuousOn.mul ((continuous_halfHeight.comp
    Complex.continuous_re).comp_continuousOn (Pm.continuousOn_planeInv.comp
      continuous_slicePoint.continuousOn fun _ hp =>
        mem_closedBall_zero_iff.2 ((norm_slicePoint hp.1).trans_le hp.2)))

/-- Away from a compact part of the front the lift vanishes. -/
theorem spaceLift_eventually_zero {v : ℝ × ℝ × ℝ} (hv : ¬v.2.1 < 0) :
    ∀ᶠ w in 𝓝[spaceBall 1] v, Pm.spaceLift w = 0 := by
  have hopen : ∀ᶠ w in 𝓝 v, 0 ≤ w.2.1 ∨ sqRadius w < (1 / 4) ^ 2 ∨
      2 * |w.2.1| < |w.1| ∨ |w.2.1| < 4 * |w.2.2| := by
    rcases (not_lt.1 hv).eq_or_lt with h | h
    · by_cases hv0 : v.1 = 0 ∧ v.2.2 = 0
      · have h0 : sqRadius v < (1 / 4) ^ 2 := by
          simp [sqRadius, ← h, hv0.1, hv0.2]
        exact (show ∀ᶠ w in 𝓝 v, sqRadius w < (1 / 4) ^ 2 from
          (isOpen_lt (by unfold sqRadius; fun_prop) continuous_const).mem_nhds h0).mono
            fun w hw => Or.inr (Or.inl hw)
      · by_cases h1 : v.1 = 0
        · have h2 : |v.2.1| < 4 * |v.2.2| := by
            rw [← h, abs_zero]
            exact mul_pos four_pos (abs_pos.2 fun e => hv0 ⟨h1, e⟩)
          exact (show ∀ᶠ w in 𝓝 v, |w.2.1| < 4 * |w.2.2| from
            (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h2).mono
              fun w hw => Or.inr (Or.inr (Or.inr hw))
        · have h2 : 2 * |v.2.1| < |v.1| := by
            rw [← h, abs_zero, mul_zero]
            exact abs_pos.2 h1
          exact (show ∀ᶠ w in 𝓝 v, 2 * |w.2.1| < |w.1| from
            (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h2).mono
              fun w hw => Or.inr (Or.inr (Or.inl hw))
    · exact (show ∀ᶠ w in 𝓝 v, 0 < w.2.1 from
        (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds h).mono
          fun w hw => Or.inl (le_of_lt hw)
  filter_upwards [hopen.filter_mono nhdsWithin_le_nhds] with w hw
  rw [spaceLift]
  split_ifs with hf
  · rcases hw with hw | hw | hw | hw
    · exact absurd hf (not_lt.2 hw)
    · have hz : (spaceCube w).2.2 ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, hw.le⟩
      rw [planeLift, sliceWindow_of_low _ hz, zero_mul, zero_mul]
    · have hy : 2 ≤ |(spaceCube w).2.1 - 1 / 2| := by
        simp only [spaceCube, add_sub_cancel_right, abs_div, abs_neg]
        rw [le_div_iff₀ (abs_pos.2 hf.ne)]
        exact hw.le
      rw [planeLift, sliceWindow_of_far hy, zero_mul, zero_mul]
    · have hx : 1 / 4 ≤ |(spaceCube w).1 - 1 / 2| := by
        simp only [spaceCube, add_sub_cancel_right, abs_div]
        rw [div_le_div_iff₀ four_pos (abs_pos.2 hf.ne)]
        linarith
      rw [max_eq_left (by linarith), mul_zero]
  · rfl

theorem continuousOn_lensSource : ContinuousOn Pm.lensSource lensDomain := by
  have hb : Continuous lensBase := by
    unfold lensBase
    exact (Complex.continuous_re.comp continuous_fst).prodMk
      ((Complex.continuous_im.comp continuous_fst).prodMk (((continuous_outerRamp.comp
        continuous_snd).mul (Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_norm.comp continuous_fst).pow 2)))).neg))
  intro q hq
  by_cases hf : (lensBase q).2.1 < 0
  · have hcube : ContinuousWithinAt (fun r => spaceCube (lensBase r))
        (lensDomain ∩ {r | (lensBase r).2.1 < 0}) q :=
      (contDiffAt_spaceCube hf).continuousAt.comp_continuousWithinAt hb.continuousWithinAt
    have hlift : ContinuousWithinAt (fun r => Pm.planeLift (spaceCube (lensBase r)).2)
        (lensDomain ∩ {r | (lensBase r).2.1 < 0}) q :=
      (Pm.continuousOn_planeLift _ ⟨(spaceCube_height_pos hf).le,
        spaceCube_height_le_one_iff.2 (lensBase_mem hq)⟩).comp
        (f := fun r => (spaceCube (lensBase r)).2) hcube.snd fun r hr =>
          ⟨(spaceCube_height_pos hr.2).le, spaceCube_height_le_one_iff.2 (lensBase_mem hr.1)⟩
    have hd : ContinuousWithinAt (fun r => cubeSpace ((spaceCube (lensBase r)).1 +
        innerRamp r.2 * (Pm.planeLift (spaceCube (lensBase r)).2 *
          max 0 (1 - 4 * |(spaceCube (lensBase r)).1 - 1 / 2|)), (spaceCube (lensBase r)).2))
        (lensDomain ∩ {r | (lensBase r).2.1 < 0}) q :=
      contDiff_cubeSpace.continuous.continuousAt.comp_continuousWithinAt
        ((hcube.fst.add ((continuous_innerRamp.comp continuous_snd).continuousWithinAt.mul
          (hlift.mul ((continuous_const.max (continuous_const.sub (continuous_const.mul
            (continuous_id.sub continuous_const).abs))).continuousAt.comp_continuousWithinAt
              hcube.fst)))).prodMk hcube.snd)
    refine (continuousWithinAt_inter ((isOpen_front.preimage hb).mem_nhds hf)).1
      (hd.congr (fun r hr => ?_) ?_) <;>
    · rw [lensSource, shiftSpace, spaceLift, if_pos (by first | exact hr.2 | exact hf),
        if_pos (by first | exact hr.2 | exact hf)]
  · have hev := (hb.continuousWithinAt.tendsto_nhdsWithin fun r hr => lensBase_mem hr).eventually
      (Pm.spaceLift_eventually_zero hf)
    refine hb.continuousWithinAt.congr_of_eventuallyEq (hev.mono fun r hr => ?_) ?_
    · rw [lensSource, hr, mul_zero, shiftSpace_zero]
    · rw [lensSource, spaceLift, if_neg hf, mul_zero, shiftSpace_zero]

theorem continuousOn_sliceLift : ContinuousOn Pm.sliceLift (Metric.closedBall 0 1) := by
  intro p hp
  have hb : ∀ r : ℂ, ‖r‖ ≤ 1 → ((r.re, r.im, 0) : ℝ × ℝ × ℝ) ∈ spaceBall 1 := fun r hr => by
    show sqRadius _ ≤ 1 ^ 2
    simp only [sqRadius]
    nlinarith [Complex.sq_norm r ▸ Complex.normSq_apply r, norm_nonneg r]
  have hc : Continuous fun r : ℂ => ((r.re, r.im, 0) : ℝ × ℝ × ℝ) :=
    Complex.continuous_re.prodMk (Complex.continuous_im.prodMk continuous_const)
  by_cases hf : p.im < 0
  · have hcube : ContinuousWithinAt (fun r : ℂ => spaceCube (r.re, r.im, 0))
        (Metric.closedBall 0 1 ∩ {r | r.im < 0}) p :=
      (contDiffAt_spaceCube (v := (p.re, p.im, 0)) hf).continuousAt.comp_continuousWithinAt
        (f := fun r : ℂ => ((r.re, r.im, 0) : ℝ × ℝ × ℝ)) hc.continuousWithinAt
    have h : ContinuousWithinAt (fun r : ℂ => Pm.planeLift (spaceCube (r.re, r.im, 0)).2)
        (Metric.closedBall 0 1 ∩ {r | r.im < 0}) p :=
      (Pm.continuousOn_planeLift _ ⟨(spaceCube_height_pos (v := (p.re, p.im, 0)) hf).le,
        spaceCube_height_le_one_iff.2 (hb p (mem_closedBall_zero_iff.1 hp))⟩).comp
          (f := fun r : ℂ => (spaceCube (r.re, r.im, 0)).2) hcube.snd fun r hr =>
            ⟨(spaceCube_height_pos (v := (r.re, r.im, 0)) hr.2).le,
            spaceCube_height_le_one_iff.2 (hb r (mem_closedBall_zero_iff.1 hr.1))⟩
    refine (continuousWithinAt_inter ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      hf)).1 (h.congr (fun r hr => ?_) ?_) <;>
    · rw [sliceLift, spaceLift, if_pos (by first | exact hr.2 | exact hf),
        (spaceCube_slice (by first | exact hr.2 | exact hf)).1]
      simp
  · have hev := (hc.continuousWithinAt.tendsto_nhdsWithin
      (s := Metric.closedBall (0 : ℂ) 1) (x := p)
        fun r hr => hb r (mem_closedBall_zero_iff.1 hr)).eventually
      (Pm.spaceLift_eventually_zero (v := (p.re, p.im, 0)) hf)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (if_neg hf)

theorem continuousOn_lensTarget : ContinuousOn Pm.lensTarget lensDomain := by
  have hQ : ContinuousOn (fun q : ℂ × ℝ => Pm.planeInv q.1) lensDomain :=
    Pm.continuousOn_planeInv.comp continuousOn_fst fun q hq => hq.1
  have hL : ContinuousOn (fun q : ℂ × ℝ => Pm.sliceLift q.1) lensDomain :=
    Pm.continuousOn_sliceLift.comp continuousOn_fst fun q hq => hq.1
  exact (continuousOn_const.add (((continuous_innerRamp.comp continuous_snd).continuousOn.mul
    hL).add ((continuous_outerRamp.comp continuous_snd).continuousOn.mul
      (((continuous_halfHeight.comp Complex.continuous_re).comp_continuousOn hQ).sub hL)))).prodMk
    ((continuousOn_const.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      hQ))).prodMk (Complex.continuous_im.comp_continuousOn hQ))

/-- The fibrations have the same fibres. -/
theorem lens_fibres {q q' : ℂ × ℝ} (hq : q ∈ lensDomain) (hq' : q' ∈ lensDomain) :
    Pm.lensSource q = Pm.lensSource q' ↔ Pm.lensTarget q = Pm.lensTarget q' := by
  suffices hS : Pm.lensSource q = Pm.lensSource q' ↔
      q.1 = q'.1 ∧ outerRamp q.2 * √(1 - ‖q.1‖ ^ 2) = outerRamp q'.2 * √(1 - ‖q'.1‖ ^ 2) ∧
        innerRamp q.2 * Pm.sliceLift q.1 = innerRamp q'.2 * Pm.sliceLift q'.1 by
    rw [hS]
    have hn := mem_closedBall_zero_iff.1 hq.1
    constructor
    · rintro ⟨hp, hr, hc⟩
      rw [hp] at hn hr hc
      obtain ⟨-, hlt, heq⟩ := Pm.sliceLift_facts hn
      have hR : outerRamp q.2 * (halfHeight (Pm.planeInv q'.1).re - Pm.sliceLift q'.1) =
          outerRamp q'.2 * (halfHeight (Pm.planeInv q'.1).re - Pm.sliceLift q'.1) := by
        rcases hn.eq_or_lt with h | h
        · rw [heq h, sub_self, mul_zero, mul_zero]
        · rw [mul_right_cancel₀ (Real.sqrt_pos.2 (by nlinarith [norm_nonneg q'.1])).ne' hr]
      simp only [lensTarget, hp, hc, hR]
    · intro h
      simp only [lensTarget, Prod.mk.injEq, add_right_inj] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hp : q.1 = q'.1 := by
        have e : Pm.planeInv q.1 = Pm.planeInv q'.1 :=
          Complex.ext (mul_left_cancel₀ σ.wE_pos.ne' h2) h3
        rw [← (Pm.planeInv_mem hn).2, e, (Pm.planeInv_mem (mem_closedBall_zero_iff.1 hq'.1)).2]
      rw [hp] at h1 hn ⊢
      obtain ⟨⟨k0, k1⟩, hlt, -⟩ := Pm.sliceLift_facts hn
      set a := Pm.sliceLift q'.1
      set b := halfHeight (Pm.planeInv q'.1).re - a with hb
      have hb0 : 0 ≤ b := sub_nonneg.2 k1
      have hsep : innerRamp q.2 * a = innerRamp q'.2 * a ∧
          outerRamp q.2 * b = outerRamp q'.2 * b := by
        rcases le_total q.2 q'.2 with hle | hle
        · have := mul_le_mul_of_nonneg_right (monotone_innerRamp hle) k0
          have := mul_le_mul_of_nonneg_right (monotone_outerRamp hle) hb0
          constructor <;> linarith
        · have := mul_le_mul_of_nonneg_right (monotone_innerRamp hle) k0
          have := mul_le_mul_of_nonneg_right (monotone_outerRamp hle) hb0
          constructor <;> linarith
      refine ⟨rfl, ?_, hsep.1⟩
      rcases hn.eq_or_lt with h | h
      · rw [h]
        simp
      · rw [mul_right_cancel₀ (sub_pos.2 (hlt h)).ne' hsep.2]
  -- the fibres in the ball
  have hbase : lensBase q = lensBase q' ↔
      q.1 = q'.1 ∧ outerRamp q.2 * √(1 - ‖q.1‖ ^ 2) = outerRamp q'.2 * √(1 - ‖q'.1‖ ^ 2) := by
    simp only [lensBase, Prod.mk.injEq, neg_inj, Complex.ext_iff]
    tauto
  have hmid : lensBase q = lensBase q' →
      (innerRamp q.2 * Pm.spaceLift (lensBase q) =
          innerRamp q'.2 * Pm.spaceLift (lensBase q') ↔
        innerRamp q.2 * Pm.sliceLift q.1 = innerRamp q'.2 * Pm.sliceLift q'.1) := by
    intro e
    obtain ⟨hp, hr⟩ := hbase.1 e
    by_cases h0 : outerRamp q.2 * √(1 - ‖q.1‖ ^ 2) = 0
    · rw [eq_zero_or_outerRamp q h0, eq_zero_or_outerRamp q' (hr ▸ h0)]
      rfl
    · have hc : innerRamp q.2 = innerRamp q'.2 := by
        rw [hp] at hr h0
        have e2 := mul_right_cancel₀ (right_ne_zero_of_mul h0) hr
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul h0) with h | h
        · rw [outerRamp_of_neg h, outerRamp_of_neg (e2 ▸ h)]
        · rw [outerRamp_of_pos h, outerRamp_of_pos (e2 ▸ h)]
      rw [← e, hc, hp]
      exact iff_of_true rfl rfl
  constructor
  · intro h
    have hfront : (lensBase q).2.1 < 0 ↔ (lensBase q').2.1 < 0 := by
      rw [← shiftSpace_front (lensBase q), ← shiftSpace_front (lensBase q')]
      exact iff_of_eq (congrArg (fun v : ℝ × ℝ × ℝ => v.2.1 < 0) h)
    by_cases hf : (lensBase q).2.1 < 0
    · have hf' := hfront.1 hf
      simp only [lensSource, shiftSpace, spaceLift, if_pos hf, if_pos hf'] at h
      have h' := congrArg spaceCube h
      have hsc : ∀ (x : ℝ) {w : ℝ × ℝ × ℝ}, w.2.1 < 0 →
          spaceCube (cubeSpace (x, (spaceCube w).2)) = (x, (spaceCube w).2) := fun x _ hw =>
        spaceCube_cubeSpace (spaceCube_height_pos hw)
      rw [hsc _ hf, hsc _ hf'] at h'
      obtain ⟨hx, hyz⟩ := Prod.mk.inj h'
      obtain ⟨s1, s2⟩ := lensBase_side hf
      obtain ⟨s1', s2'⟩ := lensBase_side hf'
      obtain ⟨hξ, hc⟩ := lift_inj (Pm.planeLift_mem (spaceCube (lensBase q)).2)
        (innerRamp_mem q.2) (innerRamp_mem q'.2) s1 s2 s1' s2'
        (show (spaceCube (lensBase q)).1 - 1 / 2 + _ = (spaceCube (lensBase q')).1 - 1 / 2 + _ by
          rw [← hyz] at hx
          linarith)
      have e : lensBase q = lensBase q' := by
        rw [← cubeSpace_spaceCube hf, ← cubeSpace_spaceCube hf',
          show spaceCube (lensBase q) = spaceCube (lensBase q') from
            Prod.ext (by linarith) hyz]
      obtain ⟨hp, hr⟩ := hbase.1 e
      refine ⟨hp, hr, (hmid e).1 ?_⟩
      rw [spaceLift, spaceLift, if_pos hf, if_pos hf', ← hyz,
        show (spaceCube (lensBase q')).1 - 1 / 2 = (spaceCube (lensBase q)).1 - 1 / 2 from hξ.symm,
        ← mul_assoc, ← mul_assoc, hc]
    · have hf' : ¬(lensBase q').2.1 < 0 := fun h' => hf (hfront.2 h')
      simp only [lensSource, shiftSpace, if_neg hf, if_neg hf'] at h
      obtain ⟨hp, hr⟩ := hbase.1 h
      refine ⟨hp, hr, (hmid h).1 ?_⟩
      rw [spaceLift, spaceLift, if_neg hf, if_neg hf', mul_zero, mul_zero]
  · rintro ⟨hp, hr, hc⟩
    have e := hbase.2 ⟨hp, hr⟩
    rw [lensSource, lensSource, (hmid e).2 hc, e]

theorem image_lensSource : Pm.lensSource '' lensDomain = spaceBall 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) fun w hw => ?_
  · show sqRadius (shiftSpace _ _) ≤ 1 ^ 2
    rw [sqRadius_shiftSpace]
    exact lensBase_mem hq
  · -- every point is a base point moved
    suffices h : ∃ v ∈ spaceBall 1, ∃ c ∈ Icc (-1 : ℝ) 1,
        shiftSpace v (c * Pm.spaceLift v) = w ∧ (0 < v.2.2 → c = -1) ∧ (v.2.2 < 0 → c = 1) by
      obtain ⟨v, hv, c, hc, e, hpos, hneg⟩ := h
      set p : ℂ := ⟨v.1, v.2.1⟩
      have hv' : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤ 1 := by simpa [spaceBall, sqRadius] using hv
      have hn : ‖p‖ ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hp : p ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg p, sq_nonneg v.2.2]
      have hdom : ∀ t ∈ Icc (-1 : ℝ) 1, outerRamp t * √(1 - ‖p‖ ^ 2) = -v.2.2 →
          innerRamp t = c → w ∈ Pm.lensSource '' lensDomain := fun t ht h1 h2 => by
        refine ⟨(p, t), ⟨hp, ht⟩, ?_⟩
        have hb : lensBase (p, t) = v := by
          simp only [lensBase, h1, neg_neg]
          rfl
        rw [lensSource, hb, h2, e]
      rcases eq_or_ne v.2.2 0 with h0 | h0
      · obtain ⟨hi, ho⟩ := ramps_of_inner hc
        exact hdom (c / 2) ⟨by linarith [hc.1], by linarith [hc.2]⟩
          (by rw [ho, h0, zero_mul, neg_zero]) hi
      · have hsp : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [mul_self_pos.2 h0]
        have hsq := Real.sqrt_pos.2 hsp
        have hs : -v.2.2 / √(1 - ‖p‖ ^ 2) ∈ Icc (-1 : ℝ) 1 := by
          refine abs_le.1 ?_
          rw [abs_div, abs_neg, abs_of_pos hsq, div_le_one hsq]
          exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
        obtain ⟨t, ht, he⟩ := ramps_of_outer hs
        refine hdom t ht (by rw [he, div_mul_cancel₀ _ hsq.ne']) ?_
        rcases lt_or_gt_of_ne h0 with hv2 | hv2
        · rw [hneg hv2, outerRamp_of_pos (he ▸ div_pos (neg_pos.2 hv2) hsq)]
        · rw [hpos hv2, outerRamp_of_neg (he ▸ div_neg_of_neg_of_pos (neg_neg_of_pos hv2) hsq)]
    by_cases hf : w.2.1 < 0
    · set X := spaceCube w with hX
      have hXz : 0 < X.2.2 := spaceCube_height_pos hf
      set H := Pm.planeLift X.2
      obtain ⟨hH0, hH1⟩ : H ∈ Icc (0 : ℝ) (1 / 8) := Pm.planeLift_mem _
      have hmove : ∀ ξ c : ℝ, c ∈ Icc (-1 : ℝ) 1 →
          ξ + c * (H * max 0 (1 - 4 * |ξ|)) = X.1 - 1 / 2 → (0 < ξ → c = 1) →
          (ξ < 0 → c = -1) → ∃ v ∈ spaceBall 1, ∃ c ∈ Icc (-1 : ℝ) 1,
            shiftSpace v (c * Pm.spaceLift v) = w ∧ (0 < v.2.2 → c = -1) ∧
              (v.2.2 < 0 → c = 1) := by
        intro ξ c hc he hp hn
        have hz : 0 < ((1 / 2 + ξ, X.2) : ℝ × ℝ × ℝ).2.2 := hXz
        have hv2 : (cubeSpace (1 / 2 + ξ, X.2)).2.2 =
            -(X.2.2 * planeScale (turnSpace (1 / 2 + ξ, X.2))) * ξ := by
          rw [cubeSpace_apply]
          ring
        have hk := mul_pos hXz (planeScale_pos (turnSpace (1 / 2 + ξ, X.2)))
        refine ⟨cubeSpace (1 / 2 + ξ, X.2), ?_, c, hc, ?_, fun h => hn ?_, fun h => hp ?_⟩
        · exact cubeSpace_mem_spaceBall ⟨hXz, spaceCube_height_le_one_iff.2 hw⟩
        · rw [spaceLift, if_pos (cubeSpace_front hz), spaceCube_cubeSpace hz,
            shiftSpace_cubeSpace hz]
          refine Eq.trans ?_ (cubeSpace_spaceCube hf)
          refine congrArg cubeSpace (Prod.ext ?_ rfl)
          show 1 / 2 + ξ + c * (H * max 0 (1 - 4 * |1 / 2 + ξ - 1 / 2|)) = X.1
          rw [add_sub_cancel_left]
          linarith
        · rw [hv2] at h
          nlinarith
        · rw [hv2] at h
          nlinarith
      set x := X.1 - 1 / 2
      rcases le_or_gt |x| H with hx | hx
      · rcases hH0.eq_or_lt with h0 | h0
        · exact hmove x 0 ⟨by norm_num, by norm_num⟩ (by ring)
            (fun h => by linarith [abs_of_pos h]) (fun h => by linarith [abs_of_neg h])
        · refine hmove 0 (x / H) ⟨?_, ?_⟩ ?_ (fun h => absurd h (lt_irrefl _))
            fun h => absurd h (lt_irrefl _)
          · rw [le_div_iff₀ h0]; linarith [(abs_le.1 hx).1]
          · rw [div_le_one h0]; linarith [(abs_le.1 hx).2]
          · simp only [abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one, zero_add]
            exact div_mul_cancel₀ _ h0.ne'
      · rcases le_or_gt (1 / 4) |x| with h4 | h4
        · refine hmove x (if 0 < x then 1 else -1) (by split_ifs <;> norm_num) ?_
            (fun h => if_pos h) (fun h => if_neg (not_lt.2 h.le))
          rw [max_eq_left (by linarith)]
          ring
        · have hd : 0 < 1 - 4 * H := by linarith
          rcases lt_or_gt_of_ne (fun e : x = 0 => by rw [e, abs_zero] at hx; linarith) with
            hx0 | hx0
          · rw [abs_of_neg hx0] at hx h4
            set ξ := (x + H) / (1 - 4 * H) with hξ
            have hneg : ξ < 0 := div_neg_of_neg_of_pos (by linarith) hd
            have hm : ξ * (1 - 4 * H) = x + H := div_mul_cancel₀ _ hd.ne'
            refine hmove ξ (-1) (by norm_num) ?_ (fun h => absurd h (not_lt.2 hneg.le))
              fun _ => rfl
            rw [abs_of_neg hneg, max_eq_right (by nlinarith)]
            linarith
          · rw [abs_of_pos hx0] at hx h4
            set ξ := (x - H) / (1 - 4 * H) with hξ
            have hpos : 0 < ξ := div_pos (by linarith) hd
            have hm : ξ * (1 - 4 * H) = x - H := div_mul_cancel₀ _ hd.ne'
            refine hmove ξ 1 (by norm_num) ?_ (fun _ => rfl)
              fun h => absurd h (not_lt.2 hpos.le)
            rw [abs_of_pos hpos, max_eq_right (by nlinarith)]
            linarith
    · refine ⟨w, hw, if w.2.2 < 0 then 1 else -1, by split_ifs <;> norm_num, ?_,
        fun h => if_neg (not_lt.2 h.le), fun h => if_pos h⟩
      rw [spaceLift, if_neg hf, mul_zero, shiftSpace_zero]

theorem image_lensTarget : Pm.lensTarget '' lensDomain = σ.seamCylinder := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) fun w hw => ?_
  · have hn := mem_closedBall_zero_iff.1 hq.1
    obtain ⟨hu, hZ⟩ := (Pm.planeInv_mem hn).1
    obtain ⟨⟨k0, k1⟩, -, -⟩ := Pm.sliceLift_facts hn
    obtain ⟨i0, i1⟩ := innerRamp_mem q.2
    obtain ⟨o0, o1⟩ := outerRamp_mem hq.2
    refine σ.mem_seamCylinder_iff.2 ⟨hu, hZ, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith
  · obtain ⟨x, y, Z⟩ := w
    set u := (y - 3 / 4) / σ.wE with hu_def
    have e : ((x, y, Z) : ℝ × ℝ × ℝ) = (1 / 2 + (x - 1 / 2), 3 / 4 + σ.wE * u, Z) := by
      rw [hu_def, mul_div_cancel₀ _ σ.wE_pos.ne']
      simp
    rw [e] at hw
    obtain ⟨hu, hZ, hx⟩ := σ.mem_seamCylinder_iff.1 hw
    have hc : (⟨u, Z⟩ : ℂ) ∈ planeBox := ⟨hu, hZ⟩
    set p := Pm.toFun ⟨u, Z⟩
    have hp : p ∈ Metric.closedBall (0 : ℂ) 1 := Pm.image ▸ mem_image_of_mem _ hc
    have hQ : Pm.planeInv p = ⟨u, Z⟩ := Pm.planeInv_toFun hc
    set f : ℝ → ℝ := fun t => innerRamp t * Pm.sliceLift p +
      outerRamp t * (halfHeight u - Pm.sliceLift p)
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (show ContinuousOn f (Icc (-1) 1) from ((continuous_innerRamp.mul continuous_const).add
        (continuous_outerRamp.mul continuous_const)).continuousOn)
      (show x - 1 / 2 ∈ Icc (f (-1)) (f 1) by
        norm_num [f, innerRamp, outerRamp]
        exact ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩)
    refine ⟨(p, t), ⟨hp, ht⟩, ?_⟩
    rw [e]
    simp only [lensTarget, hQ]
    exact Prod.ext (by rw [← he]) rfl

/-- The fibrations keep the sides of the plane of the row. -/
theorem lens_side {q : ℂ × ℝ} (hq : q ∈ lensDomain) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h : 0 < e * ((Pm.lensTarget q).1 - 1 / 2)) : e * (Pm.lensSource q).2.2 < 0 := by
  have hn := mem_closedBall_zero_iff.1 hq.1
  obtain ⟨⟨k0, k1⟩, hlt, heq⟩ := Pm.sliceLift_facts hn
  set a := Pm.sliceLift q.1 with ha
  set b := halfHeight (Pm.planeInv q.1).re - a with hb
  have hb0 : 0 ≤ b := sub_nonneg.2 k1
  simp only [lensTarget, add_sub_cancel_left, ← ha, ← hb, mul_add, ← mul_assoc] at h
  have hi : 0 < e * innerRamp q.2 := by
    by_contra hle
    have ho : e * outerRamp q.2 ≤ 0 := by
      by_contra ho
      refine hle ?_
      rcases he with rfl | rfl
      · rw [outerRamp_of_pos (by linarith [not_le.1 ho])]; norm_num
      · rw [outerRamp_of_neg (by linarith [not_le.1 ho])]; norm_num
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) k0,
      mul_nonpos_of_nonpos_of_nonneg ho hb0]
  have ho : 0 ≤ e * outerRamp q.2 := by
    by_contra hlt
    rcases he with rfl | rfl
    · rw [outerRamp_of_neg (by linarith [not_le.1 hlt])] at hi
      linarith
    · rw [outerRamp_of_pos (by linarith [not_le.1 hlt])] at hi
      linarith
  set S := outerRamp q.2 * √(1 - ‖q.1‖ ^ 2) with hS
  have hS0 : 0 ≤ e * S := by
    rw [hS, ← mul_assoc]
    exact mul_nonneg ho (Real.sqrt_nonneg _)
  have hcase : 0 < e * S ∨ S = 0 ∧ 0 < a := by
    rcases hS0.eq_or_lt with h0 | h0
    · have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
      have hS' : S = 0 := (mul_eq_zero.1 h0.symm).resolve_left he0
      refine Or.inr ⟨hS', k0.lt_of_ne fun ha0 => ?_⟩
      rw [← ha0, mul_zero, zero_add] at h
      have ho' : outerRamp q.2 ≠ 0 := fun e0 => by simp [e0] at h
      have hb' : b ≠ 0 := fun e0 => by simp [e0] at h
      have hn1 : ‖q.1‖ < 1 := hn.lt_of_ne fun e1 => hb' (sub_eq_zero.2 (heq e1).symm)
      exact mul_ne_zero ho' (Real.sqrt_pos.2 (by nlinarith [norm_nonneg q.1])).ne' hS'
    · exact Or.inl h0
  rw [lensSource, shiftSpace]
  split_ifs with hf
  · set v := lensBase q with hv
    have hf' : q.1.im < 0 := hf
    have hF : 0 ≤ Pm.spaceLift v := by
      rw [spaceLift, if_pos hf]
      exact mul_nonneg (Pm.planeLift_mem _).1 (le_max_left _ _)
    have hx : (spaceCube v).1 - 1 / 2 = S / -q.1.im := by
      simp [spaceCube, hv, lensBase, hS]
      rw [div_neg, neg_div]
    have hpos : 0 < e * ((spaceCube v).1 - 1 / 2 + innerRamp q.2 * Pm.spaceLift v) := by
      rw [mul_add, hx, ← mul_div_assoc, ← mul_assoc e (innerRamp q.2)]
      rcases hcase with h1 | ⟨h1, h2⟩
      · exact add_pos_of_pos_of_nonneg (div_pos h1 (neg_pos.2 hf')) (mul_nonneg hi.le hF)
      · rw [h1, mul_zero, zero_div, zero_add]
        refine mul_pos hi ?_
        rw [hv, eq_zero_or_outerRamp q h1]
        exact h2
    rw [cubeSpace_apply]
    show e * (_ * (1 / 2 - ((spaceCube v).1 + innerRamp q.2 * Pm.spaceLift v))) < 0
    nlinarith [mul_pos (mul_pos (spaceCube_height_pos hf) (planeScale_pos (turnSpace
      ((spaceCube v).1 + innerRamp q.2 * Pm.spaceLift v, (spaceCube v).2)))) hpos]
  · rcases hcase with h1 | ⟨h1, h2⟩
    · show e * -S < 0
      linarith
    · refine absurd h2 (not_lt.2 (le_of_eq ?_))
      rw [ha, sliceLift, ← eq_zero_or_outerRamp q h1, spaceLift, if_neg hf]

/-- **The fibred coordinates**: a homeomorphism of the ball onto the cylinder which keeps the
sides of the plane of the row and is the product near the band and on the two discs over the
horizontal sides. -/
theorem exists_lens : ∃ G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    ContinuousOn G (spaceBall 1) ∧ InjOn G (spaceBall 1) ∧
      G '' spaceBall 1 = σ.seamCylinder ∧
        (∀ v ∈ spaceBall 1, (0 ≤ v.2.2 → (G v).1 ≤ 1 / 2) ∧ (v.2.2 ≤ 0 → 1 / 2 ≤ (G v).1)) ∧
          (∃ d > 0, ∀ u Z ξ, Z ∈ Icc (37 / 64 : ℝ) 1 → |u| ≤ σ.bandHalf Pm.eps Z → |ξ| ≤ d →
            G (cubeSpace (1 / 2 + ξ, (σ.band (u, Z)).1, (σ.band (u, Z)).2)) =
              (1 / 2 + ξ, 3 / 4 + σ.wE * u, Z)) ∧
            ∀ u ∈ Icc (-1 : ℝ) 1, ∀ ξ, |ξ| ≤ halfHeight u →
              G (cubeSpace (1 / 2 + ξ, 1 / 4 - σ.right * u, 1)) =
                  (1 / 2 + ξ, 3 / 4 + σ.wE * u, 37 / 64) ∧
                G (cubeSpace (1 / 2 + ξ, 3 / 4 + σ.wE * u, 1)) =
                  (1 / 2 + ξ, 3 / 4 + σ.wE * u, 1) := by
  have hK : IsCompact lensDomain := (isCompact_closedBall 0 1).prod isCompact_Icc
  obtain ⟨G, hGc, hGi, hG⟩ := exists_map_of_fibres hK Pm.continuousOn_lensSource
    Pm.continuousOn_lensTarget fun q hq q' hq' => Pm.lens_fibres hq hq'
  rw [Pm.image_lensSource] at hGc hGi
  -- the middle segments
  have key : ∀ {c : ℂ} {y z ξ : ℝ}, c ∈ planeBox → 0 < z → Pm.toFun c = slicePoint y z →
      |ξ| ≤ Pm.planeLift (y, z) →
        G (cubeSpace (1 / 2 + ξ, y, z)) = (1 / 2 + ξ, 3 / 4 + σ.wE * c.re, c.im) := by
    intro c y z ξ hc hz hP hξ
    have hQ : Pm.planeInv (slicePoint y z) = c := hP ▸ Pm.planeInv_toFun hc
    have hp : slicePoint y z ∈ Metric.closedBall (0 : ℂ) 1 :=
      hP ▸ Pm.image ▸ mem_image_of_mem _ hc
    have hL := Pm.sliceLift_slicePoint (y := y) hz
    set H := Pm.planeLift (y, z)
    obtain ⟨c', hc', he⟩ : ∃ c' ∈ Icc (-1 : ℝ) 1, c' * H = ξ := by
      rcases (Pm.planeLift_mem (y, z)).1.eq_or_lt with h0 | h0
      · refine ⟨0, by norm_num, ?_⟩
        rw [zero_mul, abs_eq_zero.1 (le_antisymm (hξ.trans_eq h0.symm) (abs_nonneg ξ))]
      · refine ⟨ξ / H, abs_le.1 ?_, div_mul_cancel₀ _ h0.ne'⟩
        rw [abs_div, abs_of_pos h0, div_le_one h0]
        exact hξ
    obtain ⟨hi, ho⟩ := ramps_of_inner hc'
    have hq : (slicePoint y z, c' / 2) ∈ lensDomain :=
      ⟨hp, by linarith [hc'.1], by linarith [hc'.2]⟩
    have hs : Pm.lensSource (slicePoint y z, c' / 2) = cubeSpace (1 / 2 + ξ, y, z) := by
      have h3 : (cubeSpace (1 / 2, y, z)).2.2 = 0 := by
        rw [cubeSpace_apply]
        ring
      have eb : lensBase (slicePoint y z, c' / 2) = cubeSpace (1 / 2, y, z) := by
        rw [eq_zero_or_outerRamp _ (by rw [ho, zero_mul])]
        exact Prod.ext rfl (Prod.ext rfl h3.symm)
      rw [lensSource, eb, spaceLift, if_pos (cubeSpace_front (p := (1 / 2, y, z)) hz),
        spaceCube_cubeSpace (p := (1 / 2, y, z)) hz,
        shiftSpace_cubeSpace (p := (1 / 2, y, z)) hz, hi]
      simp [he, H]
    rw [← hs, hG _ hq]
    simp only [lensTarget, hi, ho, hL, hQ]
    rw [he]
    ring_nf
  refine ⟨G, hGc, hGi, ?_, fun v hv => ?_, ?_, fun u hu ξ hξ => ⟨?_, ?_⟩⟩
  · rw [← Pm.image_lensSource, image_image, image_congr hG, Pm.image_lensTarget]
  · obtain ⟨q, hq, rfl⟩ := Pm.image_lensSource.symm ▸ hv
    rw [hG q hq]
    constructor <;> intro h <;> by_contra hlt
    · have := Pm.lens_side hq (e := 1) (Or.inl rfl) (by linarith [not_le.1 hlt])
      linarith
    · have := Pm.lens_side hq (e := -1) (Or.inr rfl) (by linarith [not_le.1 hlt])
      linarith
  · -- the band
    set W := {p : ℝ × ℝ | p.2 ∈ Icc (37 / 64 : ℝ) 1 ∧ |p.1| ≤ σ.bandHalf Pm.eps p.2}
    have hW : IsCompact W := by
      refine (isCompact_Icc (a := -σ.bandTop) (b := σ.bandTop)).prod
        (isCompact_Icc (a := (37 / 64 : ℝ)) (b := 1)) |>.of_isClosed_subset ?_
          fun p hp => ⟨abs_le.1 (hp.2.trans (σ.bandHalf_mem Pm.eps_mem _).2), hp.1⟩
      exact (isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le continuous_fst.abs (σ.continuous_bandHalf.comp continuous_snd))
    have hbox : ∀ p ∈ W, (⟨p.1, p.2⟩ : ℂ) ∈ planeBox := fun p hp =>
      ⟨abs_le.1 (hp.2.trans ((σ.bandHalf_mem Pm.eps_mem _).2.trans σ.bandTop_mem.2.le)), hp.1⟩
    have hpos : ∀ p ∈ W, 0 < Pm.planeLift (σ.band p) := by
      rintro ⟨u, Z⟩ hp
      obtain ⟨hy, hz, -⟩ := Pm.band_mem u Z hp.1 hp.2
      refine mul_pos (sliceWindow_pos (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (by linarith)) ?_
      rw [← Pm.eq_band u Z hp.1 hp.2, Pm.planeInv_toFun (hbox _ hp)]
      exact halfHeight_pos (lt_of_le_of_lt (hp.2.trans (σ.bandHalf_mem Pm.eps_mem _).2)
        σ.bandTop_mem.2)
    have hne : W.Nonempty := ⟨(0, 1), ⟨by norm_num, le_rfl⟩,
      by simpa using (σ.bandHalf_mem Pm.eps_mem (1 : ℝ)).1.le⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hW.exists_isMinOn hne
      (Pm.continuousOn_planeLift.comp σ.contDiff_band.continuous.continuousOn fun p hp => by
        obtain ⟨-, h1, h2⟩ := Pm.band_mem p.1 p.2 hp.1 hp.2
        exact ⟨by linarith, h2⟩)
    refine ⟨Pm.planeLift (σ.band p₀), hpos p₀ hp₀, fun u Z ξ hZ hu hξ => ?_⟩
    obtain ⟨-, hz, -⟩ := Pm.band_mem u Z hZ hu
    exact key (c := ⟨u, Z⟩) (hbox (u, Z) ⟨hZ, hu⟩) (by linarith) (Pm.eq_band u Z hZ hu)
      (hξ.trans (hmin ⟨hZ, hu⟩))
  · have hc : (⟨u, 37 / 64⟩ : ℂ) ∈ planeBox := ⟨hu, le_rfl, by norm_num⟩
    refine key hc one_pos (Pm.eq_bottom u hu) (hξ.trans_eq ?_)
    obtain ⟨hr, hr'⟩ := σ.right_mem
    have hy : |1 / 4 - σ.right * u - 1 / 2| ≤ 1 :=
      abs_le.2 ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    rw [planeLift, ← Pm.eq_bottom u hu, Pm.planeInv_toFun hc, sliceWindow_of_top hy, one_mul]
  · have hc : (⟨u, 1⟩ : ℂ) ∈ planeBox := ⟨hu, by norm_num, le_rfl⟩
    refine key hc one_pos (Pm.eq_top u hu) (hξ.trans_eq ?_)
    obtain ⟨hw, hw'⟩ := σ.wE_mem
    have hy : |3 / 4 + σ.wE * u - 1 / 2| ≤ 1 :=
      abs_le.2 ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    rw [planeLift, ← Pm.eq_top u hu, Pm.planeInv_toFun hc, sliceWindow_of_top hy, one_mul]

end PlaneMap

end FusionShape

end BordismPresentation.ModularFunctor

end
