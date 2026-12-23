import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.RegularPoint

/-!
# Self maps of the disc regular inside

A continuous self map of the closed disc that fixes the circle, has only regular points in the
open disc and takes only the origin to the origin is a bijection: the points of the open disc with
two preimages form an open and closed set.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology

namespace Canon

/-- A map of the closed disc that fixes the circle, is regular inside and takes only the origin to
the origin is a bijection of the closed disc. -/
theorem bijOn_closedBall_of_isRegularAt {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hb : MapsTo f (ball 0 1) (ball 0 1)) (hfix : ∀ z, ‖z‖ = 1 → f z = z)
    (hreg : ∀ z ∈ ball (0 : ℂ) 1, IsRegularAt f z) (h0 : f 0 = 0)
    (hone : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 → z = 0) :
    BijOn f (closedBall 0 1) (closedBall 0 1) := by
  have hsplit : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ ball 0 1 → z ∈ ball (0 : ℂ) 1 := fun z hz hfz =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => by
      rw [hfix z h, mem_ball_zero_iff, h] at hfz
      exact lt_irrefl 1 hfz)
  have hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact ball_subset_closedBall (hb (mem_ball_zero_iff.2 h))
    · rwa [hfix z h]
  -- images of open sets of the open disc are open
  have hopen : ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ 𝓝 z, ∀ᶠ w in 𝓝 (f z), ∃ y ∈ s, f y = w := by
    intro z hz s hs
    obtain ⟨ψ, hψ, hψz, -, hr⟩ := (hreg z hz).exists_inverse
    filter_upwards [hr, hψ.continuousAt.eventually_mem (hψz.symm ▸ hs)] with w hw hws
    exact ⟨ψ w, hws, hw⟩
  let S : Set (ℂ × ℂ) :=
    {p | p.1 ∈ closedBall 0 1 ∧ p.2 ∈ closedBall 0 1 ∧ f p.1 = f p.2 ∧ p.1 ≠ p.2}
  let W : Set ℂ := ball 0 1 ∩ (fun p : ℂ × ℂ => f p.1) '' S
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    obtain ⟨hw, ⟨a, b⟩, ⟨ha, hb', hab, hne⟩, rfl⟩ := hw
    have ha' := hsplit a ha hw
    have hb'' := hsplit b hb' (hab ▸ hw)
    obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hne
    filter_upwards [hopen a ha' (u ∩ ball 0 1) ((hu.inter isOpen_ball).mem_nhds ⟨hau, ha'⟩),
      hab ▸ hopen b hb'' (v ∩ ball 0 1) ((hv.inter isOpen_ball).mem_nhds ⟨hbv, hb''⟩),
      isOpen_ball.mem_nhds hw] with y ⟨a', ⟨hau', ha1⟩, hay⟩ ⟨b', ⟨hbv', hb1⟩, hby⟩ hy
    exact ⟨hy, (a', b'), ⟨ball_subset_closedBall ha1, ball_subset_closedBall hb1,
      hay.trans hby.symm, fun e : a' = b' => disjoint_left.1 huv hau' (e ▸ hbv')⟩, hay⟩
  have hclS : closure S ⊆ closedBall 0 1 ×ˢ closedBall 0 1 :=
    closure_minimal (fun p hp => ⟨hp.1, hp.2.1⟩) (isClosed_closedBall.prod isClosed_closedBall)
  have hclS' : IsCompact (closure S) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
      isClosed_closure hclS
  have heqS : ∀ p ∈ closure S, f p.1 = f p.2 := fun p hp =>
    EqOn.of_subset_closure (fun q hq => hq.2.2.1)
      (hc.comp continuous_fst.continuousOn fun q hq => (hclS hq).1)
      (hc.comp continuous_snd.continuousOn fun q hq => (hclS hq).2) subset_closure Subset.rfl hp
  have hWc : ball (0 : ℂ) 1 ∩ closure W ⊆ W := by
    rintro w ⟨hw, hwc⟩
    have hsub : W ⊆ (fun p : ℂ × ℂ => f p.1) '' closure S :=
      inter_subset_right.trans (image_mono subset_closure)
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := closure_minimal hsub
      (hclS'.image_of_continuousOn (hc.comp continuous_fst.continuousOn fun q hq =>
        (hclS hq).1)).isClosed hwc
    refine ⟨hw, (a, b), ⟨(hclS hp).1, (hclS hp).2, heqS _ hp, fun e => ?_⟩, rfl⟩
    have ha := hsplit a (hclS hp).1 hw
    obtain ⟨ψ, -, -, hl, -⟩ := (hreg a ha).exists_inverse
    obtain ⟨q, ⟨hq1, hq2⟩, hqS⟩ := mem_closure_iff_nhds.1 hp _
      (prod_mem_nhds hl (show _ ∈ 𝓝 b from (show a = b from e) ▸ hl))
    exact hqS.2.2.2 (by rw [← hq1.out, ← hq2.out, hqS.2.2.1])
  have h0W : (0 : ℂ) ∉ W := by
    rintro ⟨h, ⟨a, b⟩, ⟨ha, hb', hab, hne⟩, hfa⟩
    exact hne ((hone a (hsplit a ha (hfa.symm ▸ h)) hfa).trans
      (hone b (hsplit b hb' (hab ▸ hfa.symm ▸ h)) (hab ▸ hfa)).symm)
  have hWe : ∀ w ∈ ball (0 : ℂ) 1, w ∉ W := fun w hw hwW =>
    h0W ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hWo ⟨w, hw, hwW⟩
      (fun x hx => hWc ⟨hx.2, hx.1⟩) (mem_ball_self one_pos))
  refine ⟨hmaps, fun a ha b hb' hab => by_contra fun hne => ?_, fun w hw => ?_⟩
  · rcases (mem_closedBall_zero_iff.1 (hmaps ha)).lt_or_eq with h | h
    · exact hWe _ (mem_ball_zero_iff.2 h)
        ⟨mem_ball_zero_iff.2 h, (a, b), ⟨ha, hb', hab, hne⟩, rfl⟩
    · have key : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ = 1 → f z = z := fun z hz hfz =>
        hfix z ((mem_closedBall_zero_iff.1 hz).antisymm (not_lt.1 fun hlt =>
          (mem_ball_zero_iff.1 (hb (mem_ball_zero_iff.2 hlt))).ne hfz))
      exact hne ((key a ha h).symm.trans (hab.trans (key b hb' (hab ▸ h))))
  · rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · have himo : IsOpen (f '' ball 0 1) := isOpen_iff_mem_nhds.2 fun y ⟨z, hz, hzy⟩ =>
        hzy ▸ (hopen z hz _ (isOpen_ball.mem_nhds hz)).mono fun v hv => hv
      have himc : ball (0 : ℂ) 1 ∩ closure (f '' ball 0 1) ⊆ f '' ball 0 1 := by
        rintro y ⟨hy, hyc⟩
        obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall)
          ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed hyc
        exact ⟨z, hsplit z hz hy, rfl⟩
      exact image_mono ball_subset_closedBall
        ((convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset himo
          ⟨0, mem_ball_self one_pos, 0, mem_ball_self one_pos, h0⟩
          (fun x hx => himc ⟨hx.2, hx.1⟩) (mem_ball_zero_iff.2 h))
    · exact ⟨w, hw, hfix w h⟩

end Canon
