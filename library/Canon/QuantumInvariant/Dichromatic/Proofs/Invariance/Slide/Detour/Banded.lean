import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Graph
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Stage
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Link

/-!
# The detour is a band slide

At a site the link with the lowered circle and the line with vertical fields is banded, along the
band drawn in the plane of the chart, to the link with the graph of the detour in place of the
line.  So the link in which the line runs round the other side of the circle has the weighted sum
of the first.

## Main results

* `HandleCalculus.Detour.IsSite.isBandedAlong`: the band slide.
* `HandleCalculus.Detour.IsSite.weightedSum_eq`: the weighted sum is kept by the detour.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Set Real Canon Function
open scoped ContDiff Topology

namespace HandleCalculus.Detour

open Cerf (slideGraph)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

/-- The parameters of the band at a point of space: the first coordinate across, the second
along, both clipped. -/
def bandParam (s : ℝ) (p : E3) : ℝ × ℝ := ((1 + clip 1 s (p 0)) / 2, clip 2 s (p 1) / 2)

/-- The band with its thickening, as a map of space into the model. -/
def bandModel (δ s : ℝ) (p : E3) : Model := (bandMap (bandParam s p), δ / 8 * clip 2 s (p 2))

/-- The band with its thickening in the chart `q`. -/
def bandChart (q : Model → E3) (δ s : ℝ) (p : E3) : E3 := q (bandModel δ s p)

/-- The accuracy of clipping: small, and inside the margin of the band. -/
def IsBandMargin (s : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 / 4 ∧ InjOn bandMap (Icc (-s) (1 + s) ×ˢ Icc (-1 - s) (1 + s)) ∧
    ∀ p ∈ Icc (-s) (1 + s) ×ˢ Icc (-1 - s) (1 + s),
      Function.Injective (fderiv ℝ bandMap p) ∧ 0 < bandExit p ∧
      1 < (bandMap p).1 ^ 2 + (bandMap p).2 ^ 2 ∧ |(bandMap p).1| < 5 ∧ |(bandMap p).2| < 5

/-- There is such an accuracy. -/
theorem exists_isBandMargin : ∃ s, IsBandMargin s := by
  obtain ⟨s, hs, hinj, hb⟩ := exists_band_margin
  have hm : Icc (-min s (1 / 4)) (1 + min s (1 / 4)) ×ˢ Icc (-1 - min s (1 / 4)) (1 + min s (1 / 4))
      ⊆ Icc (-s) (1 + s) ×ˢ Icc (-1 - s) (1 + s) := by
    have := min_le_left s (1 / 4)
    exact prod_mono (Icc_subset_Icc (by linarith) (by linarith))
      (Icc_subset_Icc (by linarith) (by linarith))
  exact ⟨min s (1 / 4), lt_min hs (by norm_num), min_le_right _ _, hinj.mono hm,
    fun p hp => hb p (hm hp)⟩

section

variable {s : ℝ} (hs : IsBandMargin s)
include hs

/-- The parameters lie in the margin. -/
theorem bandParam_mem (p : E3) :
    bandParam s p ∈ Icc (-s) (1 + s) ×ˢ Icc (-1 - s) (1 + s) := by
  obtain ⟨a, b⟩ := abs_le.1 (abs_clip_le zero_le_one hs.1 (p 0))
  obtain ⟨c, d⟩ := abs_le.1 (abs_clip_le zero_le_two hs.1 (p 1))
  have := hs.1
  exact ⟨⟨by simp only [bandParam]; linarith, by simp only [bandParam]; linarith⟩,
    ⟨by simp only [bandParam]; linarith, by simp only [bandParam]; linarith⟩⟩

/-- The band in the model is injective. -/
theorem injective_bandModel {δ : ℝ} (hδ : 0 < δ) : Function.Injective (bandModel δ s) := by
  intro p p' e
  simp only [bandModel, Prod.mk.injEq] at e
  have e1 := hs.2.2.1 (bandParam_mem hs p) (bandParam_mem hs p') e.1
  simp only [bandParam, Prod.mk.injEq, div_left_inj' (two_ne_zero (α := ℝ)), add_right_inj] at e1
  have h0 := (strictMono_clip zero_le_one hs.1).injective e1.1
  have h1 := (strictMono_clip zero_le_two hs.1).injective e1.2
  have h2 := (strictMono_clip zero_le_two hs.1).injective
    (mul_left_cancel₀ (by positivity) e.2)
  ext i
  fin_cases i <;> assumption

/-- In the cube the second parameter and the height are not clipped. -/
theorem clip_of_mem_bandCube {p : E3} (hp : p ∈ bandCube) :
    clip 2 s (p 1) = p 1 ∧ clip 2 s (p 2) = p 2 :=
  ⟨clip_of_abs_le hs.1 (hp 1), clip_of_abs_le hs.1 (hp 2)⟩

/-- In the cube the band stays over `|x| ≤ 9/2` where it is not below the line. -/
theorem abs_bandMap_fst_le {p : E3} (hp : p ∈ bandCube) (hY : -3 ≤ (bandMap (bandParam s p)).2) :
    |(bandMap (bandParam s p)).1| ≤ 9 / 2 := by
  have hF := bandMap_snd_add_three (bandParam s p)
  have h0 : 0 ≤ (bandParam s p).1 := by
    have := three_sub_cos_pos (bandParam s p).2
    by_contra h
    nlinarith [mul_pos (neg_pos.2 (not_le.1 h)) this]
  obtain ⟨-, h1⟩ := (bandParam_mem hs p).1
  have hw : |(bandParam s p).2| ≤ 1 := by
    have := hp 1
    simp only [bandParam, (clip_of_mem_bandCube hs hp).1]
    rw [abs_div, abs_two]
    linarith
  have hsin := abs_sin_le_one (7 / 4 * (bandParam s p).2)
  simp only [bandMap]
  calc |(1 - (bandParam s p).1) * (9 / 2 * (bandParam s p).2) +
        (bandParam s p).1 * (2 * sin (7 / 4 * (bandParam s p).2))|
      ≤ |1 - (bandParam s p).1| * (9 / 2) + (bandParam s p).1 * 2 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg h0, abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_left (by linarith) h0
    _ ≤ 9 / 2 := by
        rcases le_or_gt (bandParam s p).1 1 with h | h
        · rw [abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos (by linarith)]
          linarith [hs.2.1]

/-- The band in the model is smooth with injective differential, which takes the vertical of the
middle plane to `δ / 8` times the vertical. -/
theorem hasFDerivAt_bandModel {δ : ℝ} (hδ : 0 < δ) (p : E3) :
    ∃ D : E3 →L[ℝ] Model, HasFDerivAt (bandModel δ s) D p ∧ Function.Injective D ∧
      (p 2 = 0 → D (EuclideanSpace.single 2 1) = (0, δ / 8)) := by
  have hpr : ∀ i : Fin 3, HasFDerivAt (fun p : E3 => p i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcl : ∀ m (i : Fin 3), HasFDerivAt (fun p : E3 => clip m s (p i))
      (deriv (clip m s) (p i) • EuclideanSpace.proj (𝕜 := ℝ) i) p := fun m i => by
    have h : HasDerivAt (clip m s) (deriv (clip m s) (p i)) (p i) :=
      ((contDiff_clip m s).differentiable (by simp) (p i)).hasDerivAt
    exact h.comp_hasFDerivAt p (hpr i)
  have hu : HasFDerivAt (fun p : E3 => bandParam s p)
      (((deriv (clip 1 s) (p 0) / 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
        ((deriv (clip 2 s) (p 1) / 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) p := by
    refine HasFDerivAt.prodMk (f₁ := fun p : E3 => (1 + clip 1 s (p 0)) / 2)
      (f₂ := fun p : E3 => clip 2 s (p 1) / 2) ?_ ?_
    · simpa [div_eq_inv_mul, smul_smul] using ((hcl 1 0).const_add 1).const_mul (2 : ℝ)⁻¹
    · simpa [div_eq_inv_mul, smul_smul] using (hcl 2 1).const_mul (2 : ℝ)⁻¹
  have hd := ((contDiff_bandMap.differentiable (by simp) _).hasFDerivAt.comp p hu).prodMk
    ((hcl 2 2).const_mul (δ / 8))
  refine ⟨_, hd, fun v v' e => ?_, fun h2 => ?_⟩
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, smul_apply,
      smul_eq_mul, Prod.mk.injEq] at e
    have e1 := ((hs.2.2.2 _ (bandParam_mem hs p)).1) e.1
    simp only [Prod.mk.injEq] at e1
    have h0 := deriv_clip_pos zero_le_one hs.1 (p 0)
    have h1 := deriv_clip_pos zero_le_two hs.1 (p 1)
    have h2 := deriv_clip_pos zero_le_two hs.1 (p 2)
    ext i
    fin_cases i
    · exact mul_left_cancel₀ (by positivity) e1.1
    · exact mul_left_cancel₀ (by positivity) e1.2
    · exact mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) e.2)
  · have hone : deriv (clip 2 s) (p 2) = 1 := by
      rw [h2, (Filter.eventuallyEq_of_mem (Icc_mem_nhds (show (-2 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 2 by norm_num)) fun u hu => clip_of_abs_le hs.1 (abs_le.2 hu) :
          clip 2 s =ᶠ[𝓝 0] id).deriv_eq, deriv_id]
    simp [hone, EuclideanSpace.proj, Fin.ext_iff, Prod.mk_zero_zero]

end

/-- The line is a profile. -/
theorem profile_line : Profile fun _ => -3 :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ => by norm_num, fun x => by nlinarith [sq_nonneg x]⟩

/-- The profiles between the detour and the graph of a slide. -/
theorem profile_mix {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    Profile fun x => (1 - l) * detourGraph x + l * slideGraph x where
  contDiff := (contDiff_const.mul contDiff_detourGraph).add (contDiff_const.mul contDiff_slideGraph)
  eq_of_large x hx := by
    rw [detourGraph_of_large (by linarith), slideGraph_of_large hx]
    ring
  abs_lt x := by
    obtain ⟨a, b⟩ := detourGraph_mem x
    obtain ⟨c, d⟩ := slideGraph_mem x
    rw [abs_lt]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left c h0,
        mul_le_mul_of_nonneg_left b (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left d h0]
  one_lt _ := one_lt_normSq_mix h0 h1

/-- The detour is a profile. -/
theorem profile_detour : Profile detourGraph := by
  simpa using profile_mix le_rfl zero_le_one

/-- The graph of a slide is a profile. -/
theorem profile_slideGraph : Profile slideGraph := by
  simpa using profile_mix zero_le_one le_rfl

namespace IsSite

variable {U : SpatialFramedLink} {i j : Fin U.numComponents} {η δ : ℝ} {q : Model → E3}
  (hs : IsSite U i j η δ q)
include hs

/-- The band lies in the box. -/
theorem bandModel_mem {s : ℝ} (hm : IsBandMargin s) (p : E3) : bandModel δ s p ∈ box η δ := by
  obtain ⟨-, -, h1, h2, h3⟩ := hm.2.2.2 _ (bandParam_mem hm p)
  refine ⟨?_, h2, h3, ?_⟩
  · show 1 - η < (bandMap (bandParam s p)).1 ^ 2 + (bandMap (bandParam s p)).2 ^ 2
    linarith [hs.chart.η_pos]
  show |δ / 8 * clip 2 s (p 2)| < δ
  rw [abs_mul, abs_of_pos (by linarith [hs.chart.δ_pos])]
  nlinarith [abs_clip_le zero_le_two hm.1 (p 2), hm.2.1, hs.chart.δ_pos,
    abs_nonneg (clip 2 s (p 2))]

/-- The band meets a point of the middle plane of the chart in one point only. -/
theorem bandModel_of_bandChart_eq {s : ℝ} (hm : IsBandMargin s) {p : E3} {P : Model}
    (hP : P ∈ box η δ) (h : bandChart q δ s p = q P) : bandModel δ s p = P :=
  hs.chart.injOn (hs.bandModel_mem hm p) hP h

omit hs in
/-- The points of the graph of a profile. -/
theorem range_lineCurve (f : ℝ → ℝ) :
    range (lineCurve q (U.curve i) f) =
      (fun x => q ((x, f x), 0)) '' Ioo (-5) 5 ∪ U.curve i '' {t | 5 ≤ |windowX t|} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    rw [lineCurve]
    split_ifs with h
    · exact .inl ⟨_, abs_lt.1 h, rfl⟩
    · exact .inr ⟨t, not_lt.1 h, rfl⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨x / (32 * π) + (0 : ℤ), ?_⟩
      rw [lineCurve, windowX_add_int (abs_lt.2 hx), if_pos (abs_lt.2 hx)]
    · exact ⟨t, by rw [lineCurve, if_neg (not_lt.2 ht)]⟩

/-- A point of the middle plane of the chart on a graph lies over the window. -/
theorem lineCurve_eq_imp {f : ℝ → ℝ} {t : ℝ} {P : Model} (hP : P ∈ box η δ)
    (hf : Profile f) (h : lineCurve q (U.curve i) f t = q P) :
    |windowX t| < 5 ∧ P = ((windowX t, f (windowX t)), 0) := by
  rcases hs.lineCurve_cases f t with ⟨hw, e⟩ | ⟨e, hn⟩
  · exact ⟨hw, hs.chart.injOn hP (hs.mem_box_graph hf hw) (h.symm.trans e)⟩
  · exact absurd ⟨P, hP, (e.symm.trans h).symm⟩ hn

/-- Equal points of two graphs carry equal fields. -/
theorem lineField_eq_of_lineCurve_eq {f g : ℝ → ℝ} (hf : Profile f) (hg : Profile g) (σ : ℝ)
    {t t' : ℝ} (h : lineCurve q (U.curve i) f t = lineCurve q (U.curve i) g t') :
    lineField q (U.framing i) f σ t = lineField q (U.framing i) g σ t' := by
  rcases hs.lineCurve_cases f t with ⟨hw, e⟩ | ⟨e, hn⟩
  · obtain ⟨hw', hP⟩ := hs.lineCurve_eq_imp (hs.mem_box_graph hf hw) hg (h.symm.trans e)
    simp only [Prod.mk.injEq, and_true] at hP
    rw [lineField, if_pos hw, lineField, if_pos hw', hP.2, hP.1]
  · rcases hs.lineCurve_cases g t' with ⟨hw', e'⟩ | ⟨e', hn'⟩
    · exact absurd ⟨_, hs.mem_box_graph hg hw', e'.symm.trans (h.symm.trans e)⟩ hn
    · obtain ⟨-, k, rfl⟩ := U.eq_imp i i t t' (e.symm.trans (h.trans e'))
      have hw : windowX (t + k) = windowX t := by simpa using windowX_periodic.int_mul k t
      have hv : U.framing i (t + k) = U.framing i t := by
        simpa using (U.isFraming i).periodic.int_mul k t
      simp only [lineField, hw, hv]
      split_ifs with h5
      · have hx : U.curve i t ∈ q '' box η δ := ⟨_, hs.mem_box_graph hf h5, by
          rw [← e, lineCurve, if_pos h5]⟩
        exact absurd hx hn
      · rfl

/-- The circle of radius two lies in the box at every height of the box. -/
theorem mem_box_circle {z : ℝ} (hz : |z| < δ) (t : ℝ) :
    (((2 * cos (2 * π * t), 2 * sin (2 * π * t)), z) : Model) ∈ box η δ := by
  refine ⟨?_, ?_, ?_, hz⟩
  · show 1 - η < (2 * cos _) ^ 2 + (2 * sin _) ^ 2
    nlinarith [sin_sq_add_cos_sq (2 * π * t), hs.chart.η_pos]
  · show |2 * cos _| < 5
    rw [abs_mul, abs_two]
    linarith [abs_cos_le_one (2 * π * t)]
  · show |2 * sin _| < 5
    rw [abs_mul, abs_two]
    linarith [abs_sin_le_one (2 * π * t)]

omit hs in
/-- The lowered circle at the full share has radius two, with the vertical as its field. -/
theorem circlePoint_one (t : ℝ) :
    circlePoint δ 1 t = ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), -(δ / 2)) ∧
      circleVector 1 t = ((0 : ℝ × ℝ), (1 : ℝ)) := by
  refine ⟨?_, by simp [circleVector]⟩
  simp [circlePoint]
  norm_num

variable (h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
include h1

/-- The parallels of the lowered circle at full share. -/
theorem pushOff_stage {f : ℝ → ℝ} (hf : Profile f) {r : ℝ} (hr : r ∈ Icc 0 (δ / 2)) (t : ℝ) :
    (hs.stage hf 1 h1).pushOff j r t =
      q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), -(δ / 2) + r) := by
  show hs.stageCurve f 1 j t + r • hs.stageField f 1 1 j t = _
  have hd := hs.chart.δ_pos
  have m1 := hs.mem_box_circle (z := -(δ / 2)) (abs_lt.2 ⟨by linarith, by linarith⟩) t
  have m2 := hs.mem_box_circle (z := -(δ / 2) + r)
    (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) t
  obtain ⟨ep, ev⟩ := circlePoint_one (δ := δ) t
  rw [hs.stageCurve_circle, hs.stageField_circle, circleCurve, circleField, ep, ev,
    hs.chart.affine _ m1, hs.chart.affine _ m2, hs.chart.fderiv_vertical m1]
  module

/-- The line with a vertical field beside the lowered circle is banded to the detour. -/
theorem isBandedAlong : ∃ φ : E3 → E3,
    (hs.stage profile_line 1 h1).IsBandedAlong (hs.stage profile_detour 1 h1) (Equiv.refl _) i j
      (δ / 2) φ := by
  obtain ⟨s, hm⟩ := exists_isBandMargin
  have hd := hs.chart.δ_pos
  set A := hs.stage profile_line 1 h1
  set B := hs.stage profile_detour 1 h1
  have hAi : A.curve i = lineCurve q (U.curve i) fun _ => -3 := hs.stageCurve_line _ _
  have hBi : B.curve i = lineCurve q (U.curve i) detourGraph := hs.stageCurve_line _ _
  have hAvi : A.framing i = lineField q (U.framing i) (fun _ => -3) 1 := hs.stageField_line _ _ _
  have hBvi : B.framing i = lineField q (U.framing i) detourGraph 1 := hs.stageField_line _ _ _
  have hAj : A.curve j = circleCurve q δ 1 := hs.stageCurve_circle _ _
  have hAvj : A.framing j = circleField q δ 1 := hs.stageField_circle _ _ _
  have hcirc : ∀ r ∈ Icc (0 : ℝ) (δ / 2), ∀ t,
      (((2 * cos (2 * π * t), 2 * sin (2 * π * t)), -(δ / 2) + r) : Model) ∈ box η δ :=
    fun r hr t => hs.mem_box_circle (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) t
  have hε : δ / 2 ∈ Icc (0 : ℝ) (δ / 2) := ⟨by linarith, le_rfl⟩
  have hcube : ∀ x : ℝ × ℝ, |x.1| ≤ 1 → |x.2| ≤ 2 →
      WithLp.toLp 2 ![x.1, x.2, 0] ∈ bandCube := fun x ha hb k => by
    fin_cases k <;> simp <;> linarith
  -- a point of the band over given parameters
  have hback : ∀ u w : ℝ, u ∈ Icc (0 : ℝ) 1 → |w| ≤ 1 →
      q (bandMap (u, w), 0) ∈ bandChart q δ s '' bandCube := fun u w hu hw => by
    have ha : |2 * u - 1| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hb : |2 * w| ≤ 2 := by rw [abs_mul, abs_two]; linarith
    refine ⟨_, hcube (2 * u - 1, 2 * w) ha hb, ?_⟩
    simp [bandChart, bandModel, bandParam, clip_of_abs_le hm.1 ha, clip_of_abs_le hm.1 hb,
      clip_of_abs_le hm.1 (show |(0 : ℝ)| ≤ 2 by norm_num)]
  -- a point of the cube over a point of the middle plane
  have hfwd : ∀ p ∈ bandCube, ∀ P : ℝ × ℝ, ((P, 0) : Model) ∈ box η δ →
      bandChart q δ s p = q (P, 0) → p 2 = 0 ∧ bandMap (bandParam s p) = P ∧
        (bandParam s p).2 = p 1 / 2 := fun p hp P hP h => by
    have e := hs.bandModel_of_bandChart_eq hm hP h
    simp only [bandModel, Prod.mk.injEq, (clip_of_mem_bandCube hm hp).2] at e
    exact ⟨(mul_eq_zero.1 e.2).resolve_left (by positivity), e.1,
      by simp only [bandParam, (clip_of_mem_bandCube hm hp).1]⟩
  have hu0 : ∀ p, (bandParam s p).1 = 0 → p 0 = -1 := fun p h => by
    refine (strictMono_clip zero_le_one hm.1).injective (a₁ := p 0) (a₂ := -1) ?_
    rw [clip_of_abs_le hm.1 (show |(-1 : ℝ)| ≤ 1 by norm_num)]
    simp only [bandParam] at h
    linarith
  have hu1 : ∀ p, (bandParam s p).1 = 1 → p 0 = 1 := fun p h => by
    refine (strictMono_clip zero_le_one hm.1).injective (a₁ := p 0) (a₂ := 1) ?_
    rw [clip_of_abs_le hm.1 (show |(1 : ℝ)| ≤ 1 by norm_num)]
    simp only [bandParam] at h
    linarith
  have hside : ∀ p : E3, |p 0| = 1 → |p 1| ≤ 2 → p 2 = 0 →
      p ∈ bandCube ∧ bandChart q δ s p = q (bandMap ((1 + p 0) / 2, p 1 / 2), 0) :=
    fun p h0 h1' h2 => by
      refine ⟨fun k => ?_, ?_⟩
      · fin_cases k
        · simp [h0]
        · exact h1'
        · simp [h2]
      · simp [bandChart, bandModel, bandParam, clip_of_abs_le hm.1 h0.le,
          clip_of_abs_le hm.1 h1', h2, clip_of_abs_le hm.1 (show |(0 : ℝ)| ≤ 2 by norm_num)]
  have hvert : ∀ p ∈ bandCube, p 2 = 0 → ∀ v : E3,
      v = fderiv ℝ q (bandMap (bandParam s p), 0) (0, 1) →
        ∃ c : ℝ, 0 < c ∧ v = c • fderiv ℝ (bandChart q δ s) p (EuclideanSpace.single 2 1) :=
    fun p hp h2 v hv => by
      obtain ⟨D, hD, -, hDe⟩ := hasFDerivAt_bandModel hm hd p
      have hP : bandModel δ s p = (bandMap (bandParam s p), 0) := by
        simp [bandModel, h2,
          clip_of_abs_le hm.1 (show |(0 : ℝ)| ≤ 2 by norm_num)]
      have hc := ((hs.chart.hasFDerivAt (hs.bandModel_mem hm p)).comp p hD).fderiv
      refine ⟨8 / δ, by positivity, ?_⟩
      rw [show bandChart q δ s = q ∘ bandModel δ s from rfl, hc, ContinuousLinearMap.comp_apply,
        hDe h2, ← map_smul, hv, hP]
      congr 1
      simp [hd.ne']
  have hline5 : ∀ {f : ℝ → ℝ}, Profile f → ∀ {x : ℝ}, |x| ≤ 9 / 2 →
      fderiv ℝ q ((x, f x), 0) (lineVector 1 x) = fderiv ℝ q ((x, f x), 0) (0, 1) :=
    fun {_} _ {x} hx => by
      rw [lineVector, turnShare_of_small (by nlinarith [sq_abs x, abs_nonneg x])]
      simp [Prod.mk_zero_zero]
  have hcfield : ∀ t, circleField q δ 1 t =
      fderiv ℝ q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), 0) (0, 1) := fun t => by
    have hP := hcirc 0 ⟨le_rfl, by linarith⟩ t
    rw [add_zero] at hP
    obtain ⟨ep, ev⟩ := circlePoint_one (δ := δ) t
    rw [circleField, ep, ev, hs.chart.fderiv_vertical hP]
  have hpush : ∀ t, A.pushOff j (δ / 2) t =
      q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), 0) := fun t => by
    rw [hs.pushOff_stage h1 _ hε, neg_add_cancel]
  refine ⟨bandChart q δ s, hs.ne, ⟨by linarith, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr t
    have hev : A.pushOff j r = fun t =>
        q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), -(δ / 2) + r) :=
      funext fun t => hs.pushOff_stage h1 _ hr t
    have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * π)
    have hm' := hcirc r hr t
    have hda := (hs.chart.hasFDerivAt hm').comp_hasDerivAt_of_eq t
      (((h.cos.const_mul (2 : ℝ)).prodMk (h.sin.const_mul (2 : ℝ))).prodMk
        (hasDerivAt_const t (-(δ / 2) + r))) rfl
    have hfield : A.framing j t =
        fderiv ℝ q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), -(δ / 2) + r) (0, 1) := by
      rw [hAvj, hcfield, hs.chart.fderiv_vertical hm']
    rw [hev, show (fun t => q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), -(δ / 2) + r)) =
      q ∘ (fun t => (((2 * cos (2 * π * t), 2 * sin (2 * π * t)), -(δ / 2) + r) : Model)) from rfl,
      hda.deriv, hfield]
    have hne : ((2 * (-sin (2 * π * t) * (2 * π)), 2 * (cos (2 * π * t) * (2 * π))) : ℝ × ℝ) ≠
        0 := fun e => by
      simp only [Prod.mk_eq_zero, mul_eq_zero, two_ne_zero, false_or, neg_eq_zero,
        pi_ne_zero, or_false] at e
      nlinarith [sin_sq_add_cos_sq (2 * π * t)]
    rw [LinearIndependent.pair_iff' ((map_ne_zero_iff _ (hs.chart.fderiv_injective _ hm')).2
      fun e => hne (congrArg Prod.fst e))]
    intro a e
    rw [← map_smul] at e
    simpa using congrArg Prod.snd (hs.chart.fderiv_injective _ hm' e)
  · intro r hr r' hr' t u e
    rw [hs.pushOff_stage h1 _ hr, hs.pushOff_stage h1 _ hr'] at e
    have e' := hs.chart.injOn (hcirc r hr t) (hcirc r' hr' u) e
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, two_ne_zero, or_false, add_right_inj] at e'
    refine ⟨e'.2, (U.eq_imp j j t u ?_).2⟩
    rw [(hs.circle t).1, (hs.circle u).1, e'.1.1, e'.1.2]
  · intro l hl r hr t u e
    rw [hs.pushOff_stage h1 _ hr] at e
    change Fin U.numComponents at l
    rcases eq_or_ne l i with rfl | hi
    · rw [hAi] at e
      obtain ⟨-, hP⟩ := hs.lineCurve_eq_imp (hcirc r hr t) profile_line e.symm
      simp only [Prod.mk.injEq] at hP
      nlinarith [sin_le_one (2 * π * t), neg_one_le_sin (2 * π * t), hP.1.2]
    · refine hs.others l hi hl u ⟨_, hcirc r hr t, e.trans ?_⟩
      exact congrFun (hs.stageCurve_of_ne _ _ hi hl) u
  · have hg : ContDiff ℝ ∞ (bandModel δ s) := by
      have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : E3 => p i := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      exact (contDiff_bandMap.comp (((contDiff_const.add ((contDiff_clip 1 s).comp (hp 0))).div_const
        _).prodMk (((contDiff_clip 2 s).comp (hp 1)).div_const _))).prodMk
          (contDiff_const.mul ((contDiff_clip 2 s).comp (hp 2)))
    exact hs.chart.contDiffOn.comp_contDiff hg (hs.bandModel_mem hm)
  · exact fun p p' e => injective_bandModel hm hd
      (hs.chart.injOn (hs.bandModel_mem hm p) (hs.bandModel_mem hm p') e)
  · intro p
    obtain ⟨D, hD, hDi, -⟩ := hasFDerivAt_bandModel hm hd p
    have hc := ((hs.chart.hasFDerivAt (hs.bandModel_mem hm p)).comp p hD).fderiv
    rw [show bandChart q δ s = q ∘ bandModel δ s from rfl, hc]
    exact (hs.chart.fderiv_injective _ (hs.bandModel_mem hm p)).comp hDi
  · intro l hl
    change Fin U.numComponents at l
    change hs.stageCurve detourGraph 1 l = hs.stageCurve (fun _ => -3) 1 l ∧
      hs.stageField detourGraph 1 1 l = hs.stageField (fun _ => -3) 1 1 l
    rcases eq_or_ne l j with rfl | hj
    · simp only [hs.stageCurve_circle, hs.stageField_circle, and_self]
    · simp only [hs.stageCurve_of_ne _ _ hl hj, hs.stageField_of_ne _ _ _ hl hj, and_self]
  · intro l hl
    change Fin U.numComponents at l
    rw [disjoint_right]
    rintro _ ⟨p, hp, rfl⟩ ⟨t, ht⟩
    change hs.stageCurve (fun _ => -3) 1 l t = bandChart q δ s p at ht
    rcases eq_or_ne l j with rfl | hj
    · rw [hs.stageCurve_circle] at ht
      have e := hs.bandModel_of_bandChart_eq hm (hs.circlePoint_mem h1 t) ht.symm
      simp only [bandModel, circlePoint, Prod.mk.injEq, (clip_of_mem_bandCube hm hp).2] at e
      nlinarith [hp 2, neg_abs_le (p 2)]
    · rw [hs.stageCurve_of_ne _ _ hl hj] at ht
      exact hs.others l hl hj t ⟨_, hs.bandModel_mem hm p, ht.symm⟩
  · rw [hAi, range_lineCurve]
    ext p
    refine ⟨fun ⟨hp, hc⟩ => ?_, fun ⟨h0, h1', h2⟩ => ?_⟩
    · rcases hp with ⟨x, hx, e⟩ | ⟨t, ht, e⟩
      · obtain ⟨h2, hM, -⟩ := hfwd p hc _ (hs.mem_box_graph profile_line (abs_lt.2 hx)) e.symm
        have hF := bandMap_snd_add_three (bandParam s p)
        rw [hM] at hF
        refine ⟨hu0 p ((mul_eq_zero.1 (by linarith : (bandParam s p).1 *
          (3 - 2 * cos (7 / 4 * (bandParam s p).2)) = 0)).resolve_right
            (three_sub_cos_pos _).ne'), hc 1, h2⟩
      · exact absurd (hs.window t ⟨_, hs.bandModel_mem hm p, e.symm⟩) (not_lt.2 ht)
    · obtain ⟨hc, e⟩ := hside p (by simp [h0]) h1' h2
      refine ⟨.inl ⟨9 / 4 * p 1, abs_lt.1 ?_, ?_⟩, hc⟩
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
        linarith
      · rw [e, h0]
        simp [bandMap]
        ring_nf
  · rw [show range (A.pushOff j (δ / 2)) =
      range fun t => q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), 0) from congrArg range
        (funext hpush)]
    ext p
    refine ⟨fun ⟨⟨t, e⟩, hc⟩ => ?_, fun ⟨h0, h1', h2⟩ => ?_⟩
    · have hP := hcirc (δ / 2) hε t
      rw [neg_add_cancel] at hP
      obtain ⟨h2, hM, -⟩ := hfwd p hc _ hP e.symm
      have hN := bandMap_normSq (bandParam s p)
      rw [hM] at hN
      have hne := (hm.2.2.2 _ (bandParam_mem hm p)).2.1
      have h0 : (1 - (bandParam s p).1) * bandExit (bandParam s p) = 0 := by
        linear_combination (4 : ℝ) * sin_sq_add_cos_sq (2 * π * t) - hN
      refine ⟨hu1 p ?_, hc 1, h2⟩
      linarith [(mul_eq_zero.1 h0).resolve_right hne.ne']
    · obtain ⟨hc, e⟩ := hside p (by simp [h0]) h1' h2
      refine ⟨⟨(7 / 8 * p 1 - π / 2) / (2 * π), ?_⟩, hc⟩
      rw [e, h0]
      show q _ = q _
      rw [mul_div_cancel₀ _ two_pi_pos.ne', cos_sub_pi_div_two, sin_sub_pi_div_two]
      simp [bandMap]
      ring_nf
  · intro r hr t p hp h2 e
    rw [hs.pushOff_stage h1 _ ⟨hr.1, hr.2.le⟩] at e
    have e' := hs.bandModel_of_bandChart_eq hm (hcirc r ⟨hr.1, hr.2.le⟩ t) e
    simp only [bandModel, Prod.mk.injEq, h2,
      clip_of_abs_le hm.1 (show |(0 : ℝ)| ≤ 2 by norm_num), mul_zero] at e'
    linarith [hr.2, e'.2]
  · show range (B.curve i) \ _ = _
    rw [hBi, hAi, show range (A.pushOff j (δ / 2)) =
      range fun t => q ((2 * cos (2 * π * t), 2 * sin (2 * π * t)), 0) from congrArg range
        (funext hpush), range_lineCurve, range_lineCurve]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩, hn⟩
      · refine ⟨?_, hn⟩
        rcases detourGraph_cases x with ⟨hx2, e⟩ | ⟨e, -⟩ | ⟨P, hP, -, e⟩
        · refine .inr ?_
          have hsq : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := sq_sqrt (by linarith)
          have hx' : |x / 2| ≤ 1 := by
            rw [abs_le]
            constructor <;> nlinarith [sqrt_nonneg (4 - x ^ 2)]
          obtain ⟨a, b⟩ := abs_le.1 hx'
          refine ⟨arccos (x / 2) / (2 * π), ?_⟩
          show q _ = q _
          rw [e, mul_div_cancel₀ _ two_pi_pos.ne', cos_arccos a b, sin_arccos]
          rw [show (1 : ℝ) - (x / 2) ^ 2 = (√(4 - x ^ 2) / 2) ^ 2 by rw [div_pow, div_pow, hsq]; ring,
            sqrt_sq (by positivity)]
          congr 3 <;> ring
        · exact .inl (.inl ⟨x, hx, by simp only [e]⟩)
        · refine absurd ?_ hn
          have := hback P.1 P.2 hP.1 (abs_le.2 hP.2)
          rwa [Prod.mk.eta, e] at this
      · exact ⟨.inl (.inr ⟨t, ht, rfl⟩), hn⟩
    · rintro z ⟨(⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, rfl⟩, hn⟩
      · refine ⟨.inl ⟨x, hx, ?_⟩, hn⟩
        rcases le_or_gt |x| (9 / 2) with h | h
        · refine absurd ?_ hn
          have := hback 0 (2 / 9 * x) ⟨le_rfl, zero_le_one⟩
            (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 9)]; linarith)
          have hb : bandMap (0, 2 / 9 * x) = (x, -3) := by
            simp [bandMap]
            ring
          rwa [hb] at this
        · show q ((x, detourGraph x), 0) = q ((x, -3), 0)
          rw [detourGraph_of_large (by nlinarith [sq_abs x, abs_nonneg x])]
      · exact ⟨.inr ⟨t, ht, rfl⟩, hn⟩
      · set X := 2 * cos (2 * π * t) with hX
        set Y := 2 * sin (2 * π * t) with hY
        have hXY : X ^ 2 + Y ^ 2 = 4 := by
          rw [hX, hY]
          linear_combination (4 : ℝ) * sin_sq_add_cos_sq (2 * π * t)
        rcases le_or_gt Y (-2 * cos (7 / 4)) with h | h
        · obtain ⟨w, hw, e⟩ := exists_bandMap_eq_circle hXY h
          refine absurd ?_ hn
          have := hback 1 w ⟨zero_le_one, le_rfl⟩ (abs_le.2 hw)
          rw [e] at this
          exact this
        · have hY0 : 35 / 100 < Y := by linarith [band_end_bounds.2.2]
          have hY2 : (7 / 20) ^ 2 < Y ^ 2 := by nlinarith
          have hx5 : |X| < 5 := by
            rw [abs_lt]
            constructor <;> nlinarith
          refine ⟨.inl ⟨X, abs_lt.1 hx5, ?_⟩, hn⟩
          show q ((X, detourGraph X), 0) = q ((X, Y), 0)
          rw [detourGraph_of_small (by nlinarith), show 4 - X ^ 2 = Y ^ 2 by linarith,
            sqrt_sq (by linarith)]
  · show bandChart q δ s ⁻¹' range (B.curve i) ∩ bandCube ⊆ _
    rintro p ⟨⟨t, e⟩, hp⟩
    rw [hBi] at e
    obtain ⟨hw, hP⟩ := hs.lineCurve_eq_imp (hs.bandModel_mem hm p) profile_detour e
    simp only [bandModel, Prod.mk.injEq, (clip_of_mem_bandCube hm hp).2] at hP
    refine ⟨fun h0 => ?_, (mul_eq_zero.1 hP.2).resolve_left (by positivity)⟩
    have hb : bandParam s p = ((1 + clip 1 s (p 0)) / 2, 0) := by
      simp [bandParam, h0, clip_of_abs_le hm.1 (show |(0 : ℝ)| ≤ 2 by norm_num)]
    have hX := hP.1
    rw [hb, bandMap] at hX
    simp only [mul_zero, sin_zero, add_zero, cos_zero, mul_one, Prod.mk.injEq] at hX
    rw [← hX.1, detourGraph_of_small (by norm_num)] at hX
    norm_num at hX
    linarith [hm.2.1, (bandParam_mem hm p).1.2, show (bandParam s p).1 = (1 + clip 1 s (p 0)) / 2
      from rfl]
  · intro t p hp e
    rw [hAi] at e
    obtain ⟨hw, hP⟩ := hs.lineCurve_eq_imp (hs.bandModel_mem hm p) profile_line e.symm
    simp only [bandModel, Prod.mk.injEq, (clip_of_mem_bandCube hm hp).2] at hP
    refine hvert p hp ((mul_eq_zero.1 hP.2).resolve_left (by positivity)) _ ?_
    have hx := abs_bandMap_fst_le hm hp (by rw [hP.1])
    rw [hP.1] at hx ⊢
    rw [hAvi, lineField, if_pos hw, hline5 profile_line hx]
  · intro t p hp e
    rw [hpush] at e
    have hP := hcirc (δ / 2) hε t
    rw [neg_add_cancel] at hP
    obtain ⟨h2, hM, -⟩ := hfwd p hp _ hP e
    exact hvert p hp h2 _ (by rw [hAvj, hcfield, hM])
  · intro t p hp e
    change bandChart q δ s p = B.curve i t at e
    rw [hBi] at e
    obtain ⟨hw, hP⟩ := hs.lineCurve_eq_imp (hs.bandModel_mem hm p) profile_detour e.symm
    simp only [bandModel, Prod.mk.injEq, (clip_of_mem_bandCube hm hp).2] at hP
    refine hvert p hp ((mul_eq_zero.1 hP.2).resolve_left (by positivity)) _ ?_
    have hx := abs_bandMap_fst_le hm hp (by rw [hP.1]; exact (detourGraph_mem _).1)
    rw [hP.1] at hx ⊢
    show B.framing i t = _
    rw [hBvi, lineField, if_pos hw, hline5 profile_detour hx]
  · intro t t' _ e
    change B.curve i t = A.curve i t' at e
    rw [hBi, hAi] at e
    refine ⟨1, one_pos, ?_⟩
    show B.framing i t = (1 : ℝ) • A.framing i t'
    rw [one_smul, hBvi, hAvi]
    exact hs.lineField_eq_of_lineCurve_eq profile_detour profile_line 1 e
  · intro t t' _ e
    change B.curve i t = A.pushOff j (δ / 2) t' at e
    rw [hBi, hpush] at e
    have hP := hcirc (δ / 2) hε t'
    rw [neg_add_cancel] at hP
    obtain ⟨hw, hP'⟩ := hs.lineCurve_eq_imp hP profile_detour e
    simp only [Prod.mk.injEq, and_true] at hP'
    refine ⟨1, one_pos, ?_⟩
    show B.framing i t = (1 : ℝ) • A.framing j t'
    have hx : |windowX t| ≤ 9 / 2 := by
      rw [← hP'.1, abs_mul, abs_two]
      linarith [abs_cos_le_one (2 * π * t')]
    rw [one_smul, hBvi, hAvj, hcfield, lineField, if_pos hw, hline5 profile_detour hx, hP'.1,
      hP'.2]

omit h1

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Fintype (SimpleClass C)] [IsFusionCategory k C] [IsFiniteSemisimpleSpherical k C]

/-- **The detour keeps the weighted sum**: a link and the link whose component runs round the
other side of the circle have one weighted sum, when the weights of the circle absorb those of
the component and all weights are self-dual. -/
theorem weightedSum_eq (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) (W : Fin U.numComponents → SimpleClass C → k)
    (hdual : ∀ l a, W l (t a) = W l a)
    (hW : ∀ a, W i a ≠ 0 → Absorbs (fun t : SimpleClass C => t.rep) (W j) a.rep)
    {dU : SlicedTangle (Fin U.numComponents) (SlicedTangle.NoCoupon (Fin U.numComponents)) [] []}
    (hU : dU.IsNumberedDiagram)
    {dS : SlicedTangle (Fin U.numComponents) (SlicedTangle.NoCoupon (Fin U.numComponents)) [] []}
    (hS : SlicedTangle.IsNumberedDiagram (F := hs.stage profile_slideGraph 0 h0) dS) :
    weightedSum W dU = weightedSum W dS := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨dA, hA⟩ := (hs.stage profile_line 1 h1).exists_isNumberedDiagram
  obtain ⟨dB, hB⟩ := (hs.stage profile_detour 1 h1).exists_isNumberedDiagram
  obtain ⟨dL, hL⟩ := (hs.stage profile_line 0 h0).exists_isNumberedDiagram
  obtain ⟨dM, hM⟩ := (hs.stage profile_slideGraph 1 h1).exists_isNumberedDiagram
  have hst : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hstI : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have e1 : weightedSum W dU = weightedSum W dL :=
    weightedSum_eq_of_isIsotopicVia (hs.isIsotopicVia_stage_line profile_line h0) W hU hL
  have e2 : weightedSum W dL = weightedSum W dA :=
    weightedSum_eq_of_isIsotopicVia (hs.isIsotopicVia_stage (F := fun _ _ => -3) contDiff_const
      (fun _ => profile_line) hst hst hstI profile_line profile_line h0 h1 rfl rfl
      smoothTransition.zero smoothTransition.one smoothTransition.zero smoothTransition.one) W hL
        hA
  obtain ⟨φ, hφ⟩ := hs.isBandedAlong h1
  have e3 : weightedSum W dA = weightedSum W dB :=
    weightedSum_eq_of_isBandedAlong hφ t ht W hdual hW hA hB
  have e4 : weightedSum W dB = weightedSum W dM :=
    weightedSum_eq_of_isIsotopicVia (hs.isIsotopicVia_stage
      (F := fun u x => (1 - smoothTransition u) * detourGraph x +
        smoothTransition u * slideGraph x)
      (((contDiff_const.sub (hst.comp contDiff_fst)).mul (contDiff_detourGraph.comp
        contDiff_snd)).add ((hst.comp contDiff_fst).mul (contDiff_slideGraph.comp contDiff_snd)))
      (fun u => profile_mix (hstI u).1 (hstI u).2) (σ := fun _ => 1) (τ := fun _ => 1)
      contDiff_const contDiff_const (fun _ => h1) profile_detour profile_slideGraph h1 h1
      (by simp) (by simp) rfl rfl rfl rfl) W hB hM
  have e5 : weightedSum W dM = weightedSum W dS :=
    weightedSum_eq_of_isIsotopicVia (hs.isIsotopicVia_stage (F := fun _ => slideGraph)
      (contDiff_slideGraph.comp contDiff_snd) (fun _ => profile_slideGraph)
      (σ := fun u => 1 - smoothTransition u) (τ := fun u => 1 - smoothTransition u)
      (contDiff_const.sub hst) (contDiff_const.sub hst)
      (fun u => ⟨by linarith [(hstI u).2], by linarith [(hstI u).1]⟩)
      profile_slideGraph profile_slideGraph h1 h0 rfl rfl (by simp) (by simp) (by simp) (by simp))
      W hM hS
  exact ((((e1.trans e2).trans e3).trans e4).trans e5)

end IsSite

end HandleCalculus.Detour

end
