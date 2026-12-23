import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Other.Proofs.Lemmas.Topology.Plane.InnermostChord
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The cap cut off by a chord is a disc

The cap that a chord of the closed unit disc cuts off is parametrised by the disc so that the upper
half circle runs along the chord and the lower one along the circle.

## Main results

* `Canon.exists_capDisc`
-/

noncomputable section

open Set Metric Complex
open scoped Real ComplexConjugate

namespace Canon

/-- The upper half circle in the parameter of `joinCurve`. -/
lemma image_upperHalf_eq {P : ℂ → ℂ} {v : ℝ → ℂ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * s)) = v s) :
    P '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = v '' Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨hz, him⟩, rfl⟩
    have ha := arg_nonneg_iff.2 him
    refine ⟨arg z / π, ⟨div_nonneg ha Real.pi_pos.le, (div_le_one Real.pi_pos).2 (arg_le_pi z)⟩, ?_⟩
    rw [← hv _ ⟨div_nonneg ha Real.pi_pos.le, (div_le_one Real.pi_pos).2 (arg_le_pi z)⟩,
      mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
    congr 1
    simpa [hz] using norm_mul_exp_arg_mul_I z
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨Circle.exp (π * s), ⟨Circle.norm_coe _, ?_⟩, hv s hs⟩
    rw [Circle.coe_exp, exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hs.1,
      mul_le_of_le_one_right Real.pi_pos.le hs.2⟩

/-- The cap cut off by a chord is a disc whose rim runs along the chord and along the circle. -/
theorem exists_capDisc {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    ∃ P : ℂ → ℂ, ContinuousOn P (closedBall 0 1) ∧ InjOn P (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖P z‖ ≤ 1 ∧ lineHeight a b (P z) ≤ 0) ∧
      P '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = segment ℝ a b ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → ‖P z‖ = 1 := by
  set u := segmentArc a b with hudef
  have hu : IsDiscArc u := by
    have hc := isConvexCrossCut_segmentArc (K := closedBall (0 : ℂ) 1) (p := a) (q := b)
      (by simpa [frontier_closedBall _ one_ne_zero] using ha)
      (by simpa [frontier_closedBall _ one_ne_zero] using hb) hne
      (interior_closedBall (0 : ℂ) one_ne_zero ▸ openSegment_subset_ball_of_ne
        (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hb.le) hne)
    refine ⟨hc.continuousOn, hc.injOn, by simpa [u, segmentArc], by simpa [u, segmentArc], ?_⟩
    simpa [interior_closedBall (0 : ℂ) one_ne_zero] using hc.mapsTo
  have hu0 : u 0 = a := by simp [u, segmentArc]
  have hu1 : u 1 = b := by simp [u, segmentArc]
  have hseg : u '' Icc 0 1 = segment ℝ a b := (segment_eq_image ℝ a b).symm
  have hline : ∀ x ∈ u '' Icc 0 1, lineHeight a b x = 0 := by
    rintro _ ⟨t, -, rfl⟩
    rw [hudef, segmentArc, lineHeight_combo]
    have h₁ : lineHeight a b a = 0 := by simp [lineHeight]
    have h₂ : lineHeight a b b = 0 := by simp [lineHeight, mul_im]; ring
    rw [h₁, h₂, mul_zero, mul_zero, add_zero]
  have hexp : ∀ p : ℂ, ‖p‖ = 1 → (Circle.exp (arg p) : ℂ) = p := fun p hp => by
    have := norm_mul_exp_arg_mul_I p
    rw [hp, ofReal_one, one_mul] at this
    rw [Circle.coe_exp, this]
  obtain ⟨α, β, hαβ, hβα, he0, he1⟩ : ∃ α β : ℝ, α < β ∧ β < α + 2 * π ∧
      Circle.exp α = u 0 ∧ Circle.exp β = u 1 := by
    have hne' : arg a ≠ arg b := fun h => hne (by rw [← hexp a ha, h, hexp b hb])
    rw [hu0, hu1]
    have := neg_pi_lt_arg a
    have := arg_le_pi a
    have := neg_pi_lt_arg b
    have := arg_le_pi b
    rcases hne'.lt_or_gt with h | h
    · exact ⟨arg a, arg b, h, by linarith, hexp _ ha, hexp _ hb⟩
    · refine ⟨arg a, arg b + 2 * π, by linarith, by linarith, hexp _ ha, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      exact hexp _ hb
  obtain ⟨P₁, P₂, ⟨h₁c, h₁i, h₁S⟩, ⟨h₂c, h₂i, h₂S⟩, hcover, -, h₁b, h₂b⟩ :=
    exists_sides hu hαβ hβα he0 he1
  have main : ∀ (P : ℂ → ℂ) (γ : ℝ), ContinuousOn P (closedBall 0 1) →
      InjOn P (closedBall 0 1) → MapsTo P (ball 0 1) (ball 0 1) →
      (∀ z : Circle, P z = joinCurve u (circularArc β γ) z) →
      circularArc β γ 1 = u 0 → (∃ z ∈ ball (0 : ℂ) 1, lineHeight a b (P z) < 0) →
      ∃ P : ℂ → ℂ, ContinuousOn P (closedBall 0 1) ∧ InjOn P (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖P z‖ ≤ 1 ∧ lineHeight a b (P z) ≤ 0) ∧
        P '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = segment ℝ a b ∧
        ∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → ‖P z‖ = 1 := by
    intro P γ hc hi hb' hS e11 ⟨z₀, hz₀, hlt⟩
    have e10 : u 1 = circularArc β γ 0 := by simp [circularArc, he1]
    have harc : ∀ s ∈ Icc (0 : ℝ) 1, P (Circle.exp (π * s)) = u s := fun s hs => by
      rw [hS, joinCurve_exp e10 e11 ⟨hs.1, by linarith [hs.2]⟩]
      simp [joinArcs, hs.2]
    have hsign : ∀ z ∈ ball (0 : ℂ) 1, lineHeight a b (P z) < 0 := fun z hz => by
      have hne0 : ∀ w ∈ ball (0 : ℂ) 1, lineHeight a b (P w) ≠ 0 := fun w hw h0 =>
        notMem_arc_of_mem_image_ball hi harc _ (mem_image_of_mem P hw) (hseg ▸
          mem_segment_of_lineHeight_eq_zero ha hb hne (mem_ball_zero_iff.1 (hb' hw)).le h0)
      by_contra hle
      obtain ⟨w, hw, hw0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hz₀ hz
        (f := fun w => lineHeight a b (P w))
        ((continuous_lineHeight a b).comp_continuousOn (hc.mono ball_subset_closedBall))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hlt.le, not_lt.1 hle⟩)
      exact hne0 w hw hw0
    refine ⟨P, hc, hi, fun z hz => ?_, (image_upperHalf_eq harc).trans hseg, fun z hz him => ?_⟩
    · rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact ⟨(mem_ball_zero_iff.1 (hb' (mem_ball_zero_iff.2 h))).le,
          (hsign z (mem_ball_zero_iff.2 h)).le⟩
      · have hmem : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
        refine ⟨?_, ?_⟩
        · have := (hc z hz).mono ball_subset_closedBall |>.mem_closure hmem
            (fun w hw => ball_subset_closedBall (hb' hw) : MapsTo P (ball 0 1) (closedBall 0 1))
          rwa [isClosed_closedBall.closure_eq, mem_closedBall_zero_iff] at this
        · have := (((continuous_lineHeight a b).continuousAt.comp_continuousWithinAt
            ((hc z hz).mono ball_subset_closedBall))).mem_closure (t := Iic 0) hmem
            fun w hw => (hsign w hw).le
          rwa [isClosed_Iic.closure_eq] at this
    · obtain ⟨x, hx, hxz⟩ := exists_exp_pi_mul_eq ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      have hzx : z = Circle.exp (π * x) := (congrArg Subtype.val hxz).symm
      rw [hzx, hS, joinCurve_exp e10 e11 ⟨hx.1, hx.2.le⟩]
      rcases le_or_gt x 1 with h1 | h1
      · have hsin : Real.sin (π * x) ≤ 0 := by
          have := him
          rwa [hzx, Circle.coe_exp, exp_ofReal_mul_I_im] at this
        rcases hx.1.eq_or_lt with rfl | h0
        · simp [joinArcs, hu.norm_zero]
        rcases h1.eq_or_lt with rfl | h1'
        · simp [joinArcs, hu.norm_one]
        exact absurd hsin (not_le.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (mul_lt_of_lt_one_right Real.pi_pos h1')))
      · simp only [joinArcs, not_le.2 h1, if_false, circularArc]
        exact Circle.norm_coe _
  -- a point of the open cap
  obtain ⟨w, hw, hwneg⟩ : ∃ w ∈ ball (0 : ℂ) 1, lineHeight a b w < 0 := by
    set m := u (1 / 2)
    have hm : m ∈ ball (0 : ℂ) 1 := hu.mapsTo ⟨by norm_num, by norm_num⟩
    have h0 : lineHeight a b m = 0 := hline _ (mem_image_of_mem u ⟨by norm_num, by norm_num⟩)
    have h00 : m + ((0 : ℝ) : ℂ) * (-I * (b - a)) = m := by simp
    have hev := ((show Continuous fun s : ℝ => m + (s : ℂ) * (-I * (b - a)) by fun_prop).tendsto
      0).eventually (h00.symm ▸ isOpen_ball.mem_nhds hm :
        ∀ᶠ y in nhds (m + ((0 : ℝ) : ℂ) * (-I * (b - a))), y ∈ ball (0 : ℂ) 1)
    obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Ioi 0))).exists
    refine ⟨_, hs, ?_⟩
    have e : lineHeight a b (m + (s : ℂ) * (-I * (b - a))) =
        lineHeight a b m - s * normSq (b - a) := by
      simp only [lineHeight, normSq_apply, mul_im, mul_re, sub_re, sub_im, add_re, add_im,
        conj_re, conj_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
      ring
    rw [e, h0, zero_sub, neg_lt_zero]
    exact mul_pos hs0 (normSq_pos.2 (sub_ne_zero.2 hne.symm))
  have hwu : w ∉ u '' Icc 0 1 := fun h => hwneg.ne (hline w h)
  have hin : ∀ (P : ℂ → ℂ) (γ : ℝ), (∀ z : Circle, P z = joinCurve u (circularArc β γ) z) →
      circularArc β γ 1 = u 0 → w ∈ P '' closedBall 0 1 →
      ∃ z ∈ ball (0 : ℂ) 1, lineHeight a b (P z) < 0 := by
    intro P γ hS e11 ⟨z, hz, hzw⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ⟨z, mem_ball_zero_iff.2 h, hzw ▸ hwneg⟩
    · let z' : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h⟩
      have hjr : P z ∈ range (joinCurve u (circularArc β γ)) := ⟨z', (hS z').symm⟩
      rw [range_joinCurve (by simp [circularArc, he1]) e11, hzw] at hjr
      refine hjr.elim (fun h => absurd h hwu) ?_
      rintro ⟨t, -, e⟩
      rw [← e, mem_ball_zero_iff, circularArc, Circle.norm_coe] at hw
      exact absurd hw (lt_irrefl _)
  have e1 : circularArc β α 1 = u 0 := by simp [circularArc, he0]
  have e2 : circularArc β (α + 2 * π) 1 = u 0 := by simp [circularArc, Circle.exp_add, he0]
  rcases (hcover.symm ▸ ball_subset_closedBall hw :
      w ∈ P₁ '' closedBall 0 1 ∪ P₂ '' closedBall 0 1) with h | h
  exacts [main P₁ α h₁c h₁i h₁b h₁S e1 (hin P₁ α h₁S e1 h),
    main P₂ _ h₂c h₂i h₂b h₂S e2 (hin P₂ _ h₂S e2 h)]

end Canon

end
