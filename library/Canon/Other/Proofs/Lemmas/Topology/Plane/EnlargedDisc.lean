import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension

/-!
# A closed disc in the plane extends to a larger one

An embedding of the closed unit disc in the plane extends to one of a closed disc of larger
radius: seen from a point inside, the outside of the disc is again a Jordan domain, which the
Jordan–Schoenflies theorem parametrises up to its frontier.

## Main results

* `Canon.exists_enlarged_disc`
-/

noncomputable section

open Complex Set Metric Filter Bornology
open scoped Topology

namespace Canon

/-- An embedding of the closed unit disc extends to a closed disc of larger radius. -/
theorem exists_enlarged_disc {P : ℂ → ℂ} (hc : ContinuousOn P (closedBall 0 1))
    (hi : InjOn P (closedBall 0 1)) :
    ∃ (R : ℝ) (H : ℂ → ℂ), 1 < R ∧ ContinuousOn H (closedBall 0 R) ∧ InjOn H (closedBall 0 R) ∧
      EqOn H P (closedBall 0 1) := by
  classical
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  set p₀ := P 0
  have hne : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 0 → P w - p₀ ≠ 0 := fun w hw hw0 e =>
    hw0 (hi hw h0 (sub_eq_zero.1 e))
  set b : ℂ → ℂ := fun w => (P w - p₀)⁻¹
  have hfr : frontier (closedBall (0 : ℂ) 1) = sphere 0 1 := frontier_closedBall _ one_ne_zero
  have hbne : ∀ w ∈ sphere (0 : ℂ) 1, P w - p₀ ≠ 0 := fun w hw =>
    hne w (sphere_subset_closedBall hw) (ne_zero_of_mem_unit_sphere ⟨w, hw⟩)
  obtain ⟨G, hGc, hGi, hGb, hGo, -, hGbd, -, hGf⟩ :=
    exists_extension_of_frontier (b := b) (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
      (by
        rw [hfr]
        exact ((hc.mono sphere_subset_closedBall).sub continuousOn_const).inv₀ hbne)
      (by
        rw [hfr]
        intro w hw w' hw' e
        exact hi (sphere_subset_closedBall hw) (sphere_subset_closedBall hw')
          (sub_left_injective (inv_injective e)))
  rw [interior_closedBall _ one_ne_zero] at hGo hGbd hGf
  rw [hfr] at hGb hGf
  set O := G '' ball 0 1
  have hdisj : ∀ z ∈ O, z ∉ b '' sphere 0 1 := fun z hz hz' => by
    rw [← hGf, hGo.frontier_eq] at hz'
    exact hz'.2 hz
  -- the inside of the disc, seen from its centre, is unbounded and so outside `O`
  set U := b '' (ball 0 1 \ {0})
  have hU : IsPreconnected U := by
    refine IsPreconnected.image ?_ b (((hc.mono fun w hw => ball_subset_closedBall hw.1).sub
      continuousOn_const).inv₀ fun w hw => hne w (ball_subset_closedBall hw.1) hw.2)
    rw [show ball (0 : ℂ) 1 \ {0} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) '' (Ioo 0 1 ×ˢ univ) from ?_]
    · exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
        (Continuous.continuousOn (by fun_prop))
    ext w
    constructor
    · rintro ⟨hw, hw0⟩
      exact ⟨(‖w‖, arg w), ⟨⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩, trivial⟩,
        norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      exact ⟨by simpa [norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2,
        by simp [hr.1.ne', exp_ne_zero]⟩
  have hUO : Disjoint U O := by
    by_contra hmeet
    have hsub : U ⊆ O := by
      refine hU.subset_left_of_subset_union hGo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_)
        (not_disjoint_iff_nonempty_inter.1 hmeet)
      by_cases hzc : z ∈ closure O
      · rcases (closure_eq_self_union_frontier O ▸ hzc) with h | h
        · exact .inl h
        · rw [hGf] at h
          obtain ⟨⟨w, ⟨hw, -⟩, rfl⟩, w', hw', e⟩ := And.intro hz h
          exact absurd (mem_sphere_zero_iff_norm.1 hw') (by
            rw [hi (sphere_subset_closedBall hw') (ball_subset_closedBall hw)
              (sub_left_injective (inv_injective e))]
            exact (mem_ball_zero_iff.1 hw).ne)
      · exact .inr hzc
    obtain ⟨M, hM, hOM⟩ := hGbd.exists_pos_norm_le
    have hnear : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ ball (0 : ℂ) 1 ∧ ‖P w - p₀‖ < 1 / M := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and (ball_mem_nhds _ one_pos) ?_)
      have ht : Tendsto P (𝓝 0) (𝓝 p₀) :=
        (hc.continuousAt (closedBall_mem_nhds _ one_pos)).tendsto
      filter_upwards [ht (ball_mem_nhds p₀ (one_div_pos.2 hM))] with w hw
      simpa [mem_ball, dist_eq_norm] using hw
    obtain ⟨w, ⟨hw, hwM⟩, hw0⟩ := (hnear.and self_mem_nhdsWithin).exists
    have hpos := norm_pos_iff.2 (hne w (ball_subset_closedBall hw) hw0)
    have hle := hOM _ (hsub ⟨w, ⟨hw, hw0⟩, rfl⟩)
    rw [norm_inv] at hle
    rw [lt_div_iff₀ hM] at hwM
    have := mul_le_mul_of_nonneg_left hle hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at this
    linarith
  -- `G` has no zero near the circle
  obtain ⟨η, hη, hG0⟩ : ∃ η ∈ Ioo (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, η ≤ ‖w‖ → G w ≠ 0 := by
    set C := {w | w ∈ closedBall (0 : ℂ) 1 ∧ G w = 0}
    have hC : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset
      (hGc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) fun w hw => hw.1
    rcases C.eq_empty_or_nonempty with hC' | hC'
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun w hw _ e =>
        (Set.eq_empty_iff_forall_notMem.1 hC') w ⟨hw, e⟩⟩
    obtain ⟨c, ⟨hc1, hc0⟩, hmax⟩ := hC.exists_isMaxOn hC' continuous_norm.continuousOn
    have hlt : ‖c‖ < 1 := (mem_closedBall_zero_iff.1 hc1).lt_of_ne fun e => by
      have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 e
      rw [hGb hcs] at hc0
      exact hbne c hcs (inv_eq_zero.1 hc0)
    refine ⟨(1 + ‖c‖) / 2, ⟨by linarith [norm_nonneg c], by linarith⟩, fun w hw hwη e => ?_⟩
    have : ‖w‖ ≤ ‖c‖ := hmax (show w ∈ C from ⟨hw, e⟩)
    linarith
  set ρ : ℂ → ℂ := fun w => (‖w‖ ^ 2)⁻¹ • w
  have hρn : ∀ w : ℂ, w ≠ 0 → ‖ρ w‖ = ‖w‖⁻¹ := fun w hw => by
    simp only [ρ, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp
  have hρ : ∀ w ∈ closedBall (0 : ℂ) η⁻¹, 1 ≤ ‖w‖ →
      ρ w ∈ closedBall (0 : ℂ) 1 ∧ G (ρ w) ≠ 0 := by
    intro w hw h1
    have hn := hρn w (norm_pos_iff.1 (zero_lt_one.trans_le h1))
    have hball : ρ w ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (hn ▸ inv_le_one_of_one_le₀ h1)
    exact ⟨hball, hG0 _ hball (hn ▸ (le_inv_comm₀ hη.1 (zero_lt_one.trans_le h1)).2
      (mem_closedBall_zero_iff.1 hw))⟩
  set K : Set ℂ := closedBall 0 η⁻¹ ∩ {w | 1 ≤ ‖w‖}
  let H : ℂ → ℂ := fun w => if ‖w‖ ≤ 1 then P w else p₀ + (G (ρ w))⁻¹
  have hout : ∀ w ∈ K, H w = p₀ + (G (ρ w))⁻¹ := by
    rintro w ⟨-, h1⟩
    rcases (show (1 : ℝ) ≤ ‖w‖ from h1).lt_or_eq with h | h
    · exact if_neg h.not_ge
    have hs : w ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h.symm
    rw [show ρ w = w by simp [ρ, ← h], hGb hs]
    simp [H, ← h, b]
  have hcK : ContinuousOn H K := by
    refine (continuousOn_const.add ((hGc.comp ?_ fun w hw => (hρ w hw.1 hw.2).1).inv₀
      fun w hw => (hρ w hw.1 hw.2).2)).congr hout
    exact (((continuous_norm.pow 2).continuousOn).inv₀ fun w hw =>
      pow_ne_zero 2 (zero_lt_one.trans_le hw.2).ne').smul continuousOn_id
  refine ⟨η⁻¹, H, (one_lt_inv₀ hη.1).2 hη.2, ?_, ?_,
    fun w hw => if_pos (mem_closedBall_zero_iff.1 hw)⟩
  · refine (((hc.congr fun w hw => if_pos (mem_closedBall_zero_iff.1 hw)).union_of_isClosed hcK
      isClosed_closedBall (isClosed_closedBall.inter
        (isClosed_le continuous_const continuous_norm)))
      ).mono fun w hw => ?_
    rcases le_total ‖w‖ 1 with h | h
    exacts [.inl (mem_closedBall_zero_iff.2 h), .inr ⟨hw, h⟩]
  · -- points outside have their images in `O`, those of the disc do not
    have key : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ w' ∈ closedBall (0 : ℂ) η⁻¹, 1 < ‖w'‖ →
        H w ≠ H w' := by
      intro w hw w' hw' h' e
      rw [show H w = P w from if_pos (mem_closedBall_zero_iff.1 hw),
        show H w' = p₀ + (G (ρ w'))⁻¹ from if_neg h'.not_ge, ← sub_eq_iff_eq_add'] at e
      have hO : G (ρ w') ∈ O := ⟨ρ w', mem_ball_zero_iff.2 (by
        rw [hρn w' (norm_pos_iff.1 (zero_lt_one.trans h'))]
        exact inv_lt_one_of_one_lt₀ h'), rfl⟩
      have hb : b w = G (ρ w') := by simp only [b, e, inv_inv]
      have hw0 : w ≠ 0 := fun h => (hρ w' hw' h'.le).2 (by rw [← hb, h]; simp [b, p₀])
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
      · exact disjoint_left.1 hUO ⟨w, ⟨mem_ball_zero_iff.2 h, hw0⟩, hb⟩ hO
      · exact hdisj _ hO ⟨w, mem_sphere_zero_iff_norm.2 h, hb⟩
    intro w hw w' hw' e
    rcases le_or_gt ‖w‖ 1 with h | h <;> rcases le_or_gt ‖w'‖ 1 with h' | h'
    · simp only [H, if_pos h, if_pos h'] at e
      exact hi (mem_closedBall_zero_iff.2 h) (mem_closedBall_zero_iff.2 h') e
    · exact absurd e (key w (mem_closedBall_zero_iff.2 h) w' hw' h')
    · exact absurd e.symm (key w' (mem_closedBall_zero_iff.2 h') w hw h)
    · simp only [H, if_neg h.not_ge, if_neg h'.not_ge, add_right_inj, inv_inj] at e
      have hρe := hGi (hρ w hw h.le).1 (hρ w' hw' h'.le).1 e
      have hn := congrArg norm hρe
      rw [hρn w (norm_pos_iff.1 (zero_lt_one.trans h)),
        hρn w' (norm_pos_iff.1 (zero_lt_one.trans h')), inv_inj] at hn
      simp only [ρ, hn] at hρe
      exact smul_right_injective ℂ (inv_ne_zero (pow_ne_zero 2 (zero_lt_one.trans h').ne')) hρe

end Canon

end
