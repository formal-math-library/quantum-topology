/-
The stabilised diagram of the ball.
-/
import Canon.Sutured.GeneratorSpinc
import Canon.Sutured.Models.Stabilised.Ovals

/-!
# The stabilised diagram of the ball

The zero level of the stabilised ball, with the two ovals, is an admissible diagram of the ball
with one suture with one pair of circles, which meet once.  Outside a small ball about the centre
its surface is the equatorial disc.

## Main definitions

* `Sutured.Stabilised.diagram`: the diagram.
* `Sutured.Stabilised.innerBall`: the ball outside which it is the diagram without circles.

## Main results

* `Sutured.Stabilised.isAdmissible_diagram`.
* `Sutured.Stabilised.range_inclusion_diff`: outside the ball the surface is the equatorial disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Module

noncomputable section

namespace Sutured.Stabilised

open Sutured.Test (ballSutured equatorDisc)

theorem mul_eq_zero_of_mem {C : Set Surface} (hC : C ⊆ range lowerCircle ∪ range upperCircle)
    {z : Surface} (hz : z ∈ C) : z.1 0 * z.1 1 = 0 := by
  rcases hC hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact mul_eq_zero_of_right _ (ovalPoint_mem w).1.1
  · refine mul_eq_zero_of_left ?_ _
    show swapFlip (ovalPoint w) 0 = 0
    rw [swapFlip_apply]
    simpa using (ovalPoint_mem w).1.1

theorem circleSet_one (c : Circle → Surface) :
    Manifold3.circleSet (fun _ : Fin 1 => c) = range c := by
  simp [Manifold3.circleSet, iUnion_const]

theorem isClosed_range_circles :
    IsClosed (range lowerCircle) ∧ IsClosed (range upperCircle) :=
  ⟨(isCompact_range contMDiff_lowerCircle.continuous).isClosed,
    (isCompact_range contMDiff_upperCircle.continuous).isClosed⟩

/-- The stabilised diagram of the ball with one suture. -/
def diagram : BalancedDiagram ballSutured where
  size := 1
  Surface := Surface
  inclusion := inclusion
  lower _ := lowerCircle
  upper _ := upperCircle
  field := field
  height := height
  lowerZero _ := lowerPoint
  upperZero _ := upperPoint
  tori_eq_empty := rfl
  isGradientLike := isGradientLike_field
  isEmbedding := isEmbedding_inclusion
  contMDiff := contMDiff_inclusion
  injective_mfderiv := injective_mfderiv_inclusion
  range_inclusion := range_inclusion
  positive := positive_inclusion
  lower_isSmoothEmbedding _ := isSmoothEmbedding_lowerCircle
  upper_isSmoothEmbedding _ := isSmoothEmbedding_upperCircle
  range_lower _ := image_range_lowerCircle
  range_upper _ := image_range_upperCircle
  transverse _ _ _ _ h := transverse_circles h
  lower_reaches p hp := by
    rw [circleSet_one] at hp ⊢
    exact component_meets_boundary isClosed_range_circles.1
      (fun _ hz => mul_eq_zero_of_mem subset_union_left hz) hp
  upper_reaches p hp := by
    rw [circleSet_one] at hp ⊢
    exact component_meets_boundary isClosed_range_circles.2
      (fun _ hz => mul_eq_zero_of_mem subset_union_right hz) hp

/-- All regions of the stabilised diagram reach the boundary, so it is admissible. -/
theorem isAdmissible_diagram : diagram.IsAdmissible := fun _ h _ y hy =>
  h.2.1 y ⟨hy.2, by
    show (closure (inclusion '' connectedComponentIn
      (Manifold3.circleSet (fun _ : Fin 1 => lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => upperCircle))ᶜ y) ∩ _).Nonempty
    have hy' : y ∉ Manifold3.circleSet (fun _ : Fin 1 => lowerCircle) ∪
        Manifold3.circleSet (fun _ : Fin 1 => upperCircle) := hy.2
    simp only [circleSet_one] at hy' ⊢
    exact component_meets_boundary (isClosed_range_circles.1.union isClosed_range_circles.2)
      (fun _ hz => mul_eq_zero_of_mem subset_rfl hz) hy'⟩

/-- The ball of radius `2 / 5` about the centre. -/
def innerBall : Set (ClosedBall 3) := {p | ‖p.val‖ ≤ 2 / 5}

theorem mem_interior_innerBall {p : ClosedBall 3} (h : ‖p.val‖ < 2 / 5) :
    p ∈ interior innerBall :=
  interior_maximal (t := {q : ClosedBall 3 | ‖q.val‖ < 2 / 5})
    (fun q (hq : ‖q.val‖ < 2 / 5) => hq.le)
    (isOpen_lt (continuous_norm.comp ClosedBall.continuous_val) continuous_const) h

theorem le_norm_of_notMem_interior {p : ClosedBall 3} (h : p ∉ interior innerBall) :
    2 / 5 ≤ ‖p.val‖ := le_of_not_gt fun hlt => h (mem_interior_innerBall hlt)

theorem isInteriorBall_innerBall : BalancedDiagram.IsInteriorBall innerBall := by
  let v : Space := !₂[2, 0, 0]
  let T : Space ≃ₜ Space := Homeomorph.addRight v
  let e : OpenPartialHomeomorph Space Space :=
    T.toOpenPartialHomeomorph.restrOpen (Metric.ball 0 1) Metric.isOpen_ball
  have hes : e.source = Metric.ball 0 1 := by simp [e]
  have hv : ∀ x, e x = x + v := fun _ => rfl
  have hvs : ∀ y, e.symm y = y + -v := fun _ => rfl
  obtain ⟨E, hE, hEs, hEv⟩ := ClosedBall.exists_interior_chart e
    (contDiff_id.add contDiff_const).contDiffOn
    ((contDiff_id.add contDiff_const).contDiffOn.congr fun y _ => hvs y)
    (fun x hx => by rw [hes] at hx; simpa using hx)
    (fun y hy => by
      have h := e.map_target hy
      rw [hes, Metric.mem_ball, dist_zero_right, hvs] at h
      have := (PiLp.norm_apply_le (y + -v) 0).trans h.le
      rw [Real.norm_eq_abs, abs_le] at this
      simp [v] at this
      linarith)
  have hc : (0 : ℝ) ≤ v 0 := by simp [v]
  have hsrc : ∀ p ∈ innerBall, p ∈ E.source := fun p (hp : ‖p.val‖ ≤ 2 / 5) => by
    rw [hEs, mem_preimage, hes, Metric.mem_ball, dist_zero_right]
    linarith
  have hmk : ∀ z : EuclideanHalfSpace 3, dist z.1 v ≤ 2 / 5 → ∃ p ∈ innerBall, E p = z := by
    intro z hz
    have hn : ‖z.1 - v‖ ≤ 1 := by rw [← dist_eq_norm]; linarith
    refine ⟨ClosedBall.mk (z.1 - v) hn, ?_, ?_⟩
    · show ‖z.1 - v‖ ≤ 2 / 5
      rw [← dist_eq_norm]; exact hz
    · refine Subtype.ext ?_
      rw [hEv _ (hsrc _ (by show ‖z.1 - v‖ ≤ 2 / 5; rw [← dist_eq_norm]; exact hz)), hv]
      simp
  refine ⟨E, hE, ⟨v, hc⟩, 2 / 5, by norm_num, by simp [v]; norm_num, fun z hz => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hmk z hz
    exact E.map_source (hsrc p hp)
  · ext p
    refine ⟨fun hp => ⟨E p, ?_, E.left_inv (hsrc p hp)⟩, ?_⟩
    · show dist (E p).1 v ≤ 2 / 5
      rw [hEv p (hsrc p hp), hv, dist_eq_norm, add_sub_cancel_right]
      exact hp
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hmk z hz
      rw [E.left_inv (hsrc q hq)]
      exact hq

/-- Outside the inner ball the surface is the equatorial disc. -/
theorem range_inclusion_diff :
    range inclusion \ interior innerBall = range equatorDisc \ interior innerBall := by
  ext q
  refine and_congr_left fun hq => ?_
  have h1 := le_norm_of_notMem_interior hq
  have hl : level q.val = q.val 2 := level_of_ge (by nlinarith)
  rw [range_inclusion, Sutured.Test.range_equatorDisc, mem_ofPred_eq, mem_ofPred_eq,
    height_eq_zero_iff, ClosedBall.interior_eq, hl]
  rfl

/-- The part of the equatorial disc in the inner ball is a disc. -/
theorem nonempty_homeomorph_inter :
    Nonempty (↥(range equatorDisc ∩ innerBall) ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  have hfwd : ∀ p : ↥(range equatorDisc ∩ innerBall),
      (5 / 2 : ℝ) • (⟨p.1.val 0, p.1.val 1⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rintro ⟨p, hp, hn⟩
    rw [Sutured.Test.range_equatorDisc] at hp
    have hn' : ‖p.val‖ ≤ 2 / 5 := hn
    have h : ‖(⟨p.val 0, p.val 1⟩ : ℂ)‖ = ‖p.val‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [hp.2]
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, h, Real.norm_eq_abs]
    norm_num
    linarith
  have hnorm : ∀ w : Metric.closedBall (0 : ℂ) 1,
      ‖(!₂[2 / 5 * (w : ℂ).re, 2 / 5 * (w : ℂ).im, 0] : Space)‖ ≤ 2 / 5 := fun w => by
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have h : ‖(!₂[2 / 5 * (w : ℂ).re, 2 / 5 * (w : ℂ).im, 0] : Space)‖ = 2 / 5 * ‖(w : ℂ)‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      rw [show (2 / 5 : ℝ) = Real.sqrt ((2 / 5) ^ 2) by rw [Real.sqrt_sq]; norm_num,
        ← Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      congr 1
      simp
      ring_nf
      simp only [sq_abs]
    rw [h]
    linarith
  have hmem : ∀ w : Metric.closedBall (0 : ℂ) 1,
      ClosedBall.mk (!₂[2 / 5 * (w : ℂ).re, 2 / 5 * (w : ℂ).im, 0] : Space)
        ((hnorm w).trans (by norm_num)) ∈ range equatorDisc ∩ innerBall := fun w => by
    refine ⟨?_, hnorm w⟩
    rw [Sutured.Test.range_equatorDisc]
    exact ⟨lt_of_le_of_lt (hnorm w) (by norm_num), by simp⟩
  have hc : ∀ i : Fin 3, Continuous fun p : ↥(range equatorDisc ∩ innerBall) => p.1.val i :=
    fun i => ((Sutured.Test.contDiff_coord i).continuous.comp ClosedBall.continuous_val).comp
      continuous_subtype_val
  refine ⟨{
    toFun := fun p => ⟨_, hfwd p⟩
    invFun := fun w => ⟨_, hmem w⟩
    left_inv := fun p => ?_
    right_inv := fun w => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · have h2 : p.1.val 2 = 0 := ((Sutured.Test.range_equatorDisc ▸ p.2.1 :
      p.1 ∈ {q : ClosedBall 3 | ‖q.val‖ < 1 ∧ q.val 2 = 0})).2
    refine Subtype.ext (ClosedBall.ext ?_)
    ext i
    fin_cases i <;> simp [h2] <;> ring
  · refine Subtype.ext (Complex.ext ?_ ?_) <;> simp <;> ring
  · refine Continuous.subtype_mk ?_ _
    exact ((Complex.equivRealProdCLM.symm.continuous.comp ((hc 0).prodMk (hc 1))).const_smul
      (5 / 2 : ℝ)).congr fun p => Complex.ext (by simp) (by simp)
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop

theorem circles_subset_interior :
    inclusion '' range lowerCircle ⊆ interior innerBall ∧
      inclusion '' range upperCircle ⊆ interior innerBall := by
  constructor <;> rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ <;> refine mem_interior_innerBall ?_
  · show ‖ovalPoint w‖ < 2 / 5
    nlinarith [(ovalPoint_mem w).2, norm_nonneg (ovalPoint w)]
  · show ‖swapFlip (ovalPoint w)‖ < 2 / 5
    rw [norm_swapFlip]
    nlinarith [(ovalPoint_mem w).2, norm_nonneg (ovalPoint w)]

theorem exists_inter_eq_singleton :
    ∃ p, (inclusion '' range lowerCircle) ∩ (inclusion '' range upperCircle) = {p} := by
  have hm : ((-1 : Circle) : ℂ) = -1 := by simp
  have h1 : lowerCircle (-1) = upperCircle (-1) := by
    refine Subtype.ext ?_
    show ovalPoint _ = swapFlip (ovalPoint _)
    ext i
    fin_cases i <;> simp [ovalPoint, swapFlip_apply, ovalHeight, hm]
  refine ⟨inclusion (lowerCircle (-1)), subset_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨_, ⟨s, rfl⟩, rfl⟩, _, ⟨t, rfl⟩, h⟩
    obtain ⟨hs, -⟩ := circles_eq (isEmbedding_inclusion.injective h).symm
    rw [show s = -1 from Circle.ext (hs.trans hm.symm)]
    rfl
  · rintro _ rfl
    exact ⟨mem_image_of_mem _ (mem_range_self _),
      ⟨upperCircle (-1), mem_range_self _, by rw [h1]⟩⟩

/-- The circles of the diagram in the ball. -/
theorem range_circles_inBall (i : Fin diagram.size) :
    range (diagram.inclusion ∘ diagram.lower i) = inclusion '' range lowerCircle ∧
      range (diagram.inclusion ∘ diagram.upper i) = inclusion '' range upperCircle :=
  ⟨range_comp inclusion lowerCircle, range_comp inclusion upperCircle⟩

end Sutured.Stabilised
