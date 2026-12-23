import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.SeparatedMap

/-!
# Sheets of a local homeomorphism to the plane along a compact family of points

For a local homeomorphism of a Hausdorff space to the plane and a continuous compact family of
tuples of distinct points, one radius serves all the parameters: the discs of that radius about
the images lift through the points, continuously in the parameter and disjointly in the index.

## Main definitions

* `Canon.Sheets`: the lifted discs.

## Main results

* `Canon.exists_sheets`: they exist.
* `Canon.eqOn_of_develop_eq`: lifts of a connected set are determined by one value.
-/

noncomputable section

open Set Metric Filter Topology Function

namespace Canon

variable {S T ι : Type*} [TopologicalSpace S] [TopologicalSpace T] {D : S → ℂ}

/-- Two continuous lifts of the same map on a preconnected set that agree at a point agree. -/
theorem eqOn_of_develop_eq [T2Space S] (hD : IsLocalHomeomorph D) {A : Type*} [TopologicalSpace A]
    {s : Set A} (hs : IsPreconnected s) {f g : A → S} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (he : ∀ a ∈ s, D (f a) = D (g a)) {a : A} (ha : a ∈ s)
    (hfg : f a = g a) : EqOn f g s :=
  (T2Space.isSeparatedMap D).eqOn_of_comp_eqOn hD.isLocallyInjective hs hf hg he ha hfg

/-- Discs of one radius about the images of a family of tuples of points, lifted through the
points. -/
structure Sheets (D : S → ℂ) (c : T → ι → S) where
  /-- The radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The lift at a parameter and an index of the disc moved to the image of the point. -/
  sheet : ι → T × ℂ → S
  continuousOn_sheet : ∀ i, ContinuousOn (sheet i) (univ ×ˢ ball 0 radius)
  sheet_zero : ∀ i t, sheet i (t, 0) = c t i
  develop_sheet : ∀ i t, ∀ z ∈ ball (0 : ℂ) radius, D (sheet i (t, z)) = D (c t i) + z
  injOn : ∀ t, InjOn (fun p : ι × ℂ => sheet p.1 (t, p.2)) (univ ×ˢ ball 0 radius)

/-- Along one compact family of points the lifted discs of a common radius exist and depend
continuously on the parameter. -/
private theorem exists_sheet [T2Space S] [CompactSpace T] (hD : IsLocalHomeomorph D) {c : T → S}
    (hc : Continuous c) :
    ∃ (R : ℝ) (g : T × ℂ → S), 0 < R ∧ ContinuousOn g (univ ×ˢ ball 0 R) ∧
      (∀ t, g (t, 0) = c t) ∧ ∀ t, ∀ z ∈ ball (0 : ℂ) R, D (g (t, z)) = D (c t) + z := by
  choose e he hDe using fun t₀ => hD (c t₀)
  choose r hr hrsub using fun t₀ => Metric.isOpen_iff.1 (e t₀).open_target (e t₀ (c t₀))
    ((e t₀).map_source (he t₀))
  have hN : ∀ t₀, ∀ᶠ t in 𝓝 t₀, c t ∈ (e t₀).source ∧ dist (D (c t)) (e t₀ (c t₀)) < r t₀ / 2 :=
    fun t₀ => (hc.continuousAt.eventually ((e t₀).open_source.eventually_mem (he t₀))).and
      ((hD.continuous.comp hc).continuousAt.eventually
        (ball_mem_nhds (D (c t₀)) (half_pos (hr t₀))) |>.mono fun t h => by rwa [← hDe t₀])
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover (fun t₀ => {t | c t ∈ (e t₀).source ∧
    dist (D (c t)) (e t₀ (c t₀)) < r t₀ / 2}) hN
  have hcov : ∀ t, ∃ k ∈ F, c t ∈ (e k).source ∧ dist (D (c t)) (e k (c k)) < r k / 2 := fun t => by
    obtain ⟨k, hk, ht⟩ := mem_iUnion₂.1 ((Set.ext_iff.1 hF t).2 trivial)
    exact ⟨k, hk, ht⟩
  obtain ⟨R, hR, hRF⟩ : ∃ R > 0, ∀ k ∈ F, R ≤ r k / 2 := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨F.inf' hne fun k => r k / 2, (Finset.lt_inf'_iff hne).2 fun k _ => half_pos (hr k),
        fun k hk => Finset.inf'_le _ hk⟩
  choose k hkF hks hkd using hcov
  -- near a parameter the lift is read in one chart
  have key : ∀ k₀ ∈ F, ∀ t, c t ∈ (e k₀).source → dist (D (c t)) (e k₀ (c k₀)) < r k₀ / 2 →
      ContinuousOn (fun z => (e k₀).symm (D (c t) + z)) (ball 0 R) ∧
        (e k₀).symm (D (c t) + 0) = c t ∧
        ∀ z ∈ ball (0 : ℂ) R, D (c t) + z ∈ (e k₀).target ∧
          D ((e k₀).symm (D (c t) + z)) = D (c t) + z := fun k₀ hk₀ t hs hd => by
    have hmem : ∀ z ∈ ball (0 : ℂ) R, D (c t) + z ∈ (e k₀).target := fun z hz => hrsub k₀ <| by
      rw [mem_ball, dist_eq_norm] at *
      calc _ = ‖(D (c t) - e k₀ (c k₀)) + z‖ := by rw [add_sub_right_comm]
        _ ≤ ‖D (c t) - e k₀ (c k₀)‖ + ‖z‖ := norm_add_le _ _
        _ < r k₀ := by linarith [hRF k₀ hk₀, sub_zero z ▸ hz]
    refine ⟨(e k₀).continuousOn_symm.comp (by fun_prop) hmem, ?_, fun z hz => ⟨hmem z hz, ?_⟩⟩
    · rw [add_zero, hDe k₀, (e k₀).left_inv hs]
    · rw [congrFun (hDe k₀) ((e k₀).symm _), (e k₀).right_inv (hmem z hz)]
  refine ⟨R, fun p => (e (k p.1)).symm (D (c p.1) + p.2), hR, fun p hp => ?_,
    fun t => (key _ (hkF t) t (hks t) (hkd t)).2.1,
    fun t z hz => ((key _ (hkF t) t (hks t) (hkd t)).2.2 z hz).2⟩
  set k₀ := k p.1
  have hev : ∀ᶠ q in 𝓝[univ ×ˢ ball 0 R] p,
      (e (k q.1)).symm (D (c q.1) + q.2) = (e k₀).symm (D (c q.1) + q.2) := by
    have hnear : ∀ᶠ t in 𝓝 p.1, c t ∈ (e k₀).source ∧ dist (D (c t)) (e k₀ (c k₀)) < r k₀ / 2 :=
      (hc.continuousAt.eventually ((e k₀).open_source.eventually_mem (hks _))).and
        (((hD.continuous.comp hc).dist continuous_const).continuousAt.eventually
          (gt_mem_nhds (hkd _)))
    filter_upwards [(continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      hnear, self_mem_nhdsWithin] with q hq hqm
    obtain ⟨h1, h2, h3⟩ := key _ (hkF q.1) q.1 (hks q.1) (hkd q.1)
    obtain ⟨h1', h2', h3'⟩ := key k₀ (hkF p.1) q.1 hq.1 hq.2
    exact eqOn_of_develop_eq hD (convex_ball 0 R).isPreconnected h1 h1'
      (fun z hz => by rw [(h3 z hz).2, (h3' z hz).2]) (mem_ball_self hR) (h2.trans h2'.symm) hqm.2
  have hmem := ((key k₀ (hkF _) p.1 (hks _) (hkd _)).2.2 p.2 hp.2).1
  exact ((((e k₀).continuousAt_symm hmem).comp (f := fun q : T × ℂ => D (c q.1) + q.2)
    (((hD.continuous.comp hc).comp continuous_fst).add continuous_snd).continuousAt
    ).continuousWithinAt).congr_of_eventuallyEq hev rfl

/-- Sheets exist along a compact family of tuples of distinct points. -/
theorem exists_sheets [T2Space S] [CompactSpace T] [Finite ι] (hD : IsLocalHomeomorph D)
    {c : T → ι → S} (hc : ∀ i, Continuous fun t => c t i) (hinj : ∀ t, Injective (c t)) :
    Nonempty (Sheets D c) := by
  choose R g hR hgc hg0 hgD using fun i => exists_sheet hD (hc i)
  have hev : ∀ t : T, ∀ᶠ q in 𝓝 ((0 : ℝ), t), ∀ i j, i ≠ j → ∀ v ∈ closedBall (0 : ℂ) q.1,
      ∀ w ∈ closedBall (0 : ℂ) q.1, g i (q.2, v) ≠ g j (q.2, w) := by
    intro t
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun q h => absurd hij h
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation ((hinj t).ne hij)
    have hi : ∀ (l : ι) {W : Set S}, IsOpen W → c t l ∈ W →
        ∀ᶠ p in 𝓝 (t, (0 : ℂ)), g l p ∈ W := fun l W hW hx =>
      ((hgc l).continuousAt (prod_mem_nhds univ_mem (ball_mem_nhds 0 (hR l)))).eventually_mem
        (hW.mem_nhds (by rwa [hg0]))
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hi i hU hxU)
    obtain ⟨A', hA', B', hB', hAB'⟩ := mem_nhds_prod_iff.1 (hi j hV hxV)
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hB hB')
    filter_upwards [prod_mem_nhds (Iic_mem_nhds hδ) (inter_mem hA hA')] with q hq _ v hv w hw he
    exact (disjoint_left.1 hUV
      (show g i (q.2, v) ∈ U from hAB ⟨hq.2.1, (hball (closedBall_subset_closedBall hq.1 hv)).1⟩))
      (he ▸ show g j (q.2, w) ∈ V from
        hAB' ⟨hq.2.2, (hball (closedBall_subset_closedBall hq.1 hw)).2⟩)
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, ∀ t : T, ∀ i j, i ≠ j → ∀ v ∈ closedBall (0 : ℂ) s,
      ∀ w ∈ closedBall (0 : ℂ) s, g i (t, v) ≠ g j (t, w) :=
    (isCompact_univ (X := T)).eventually_forall_of_forall_eventually (fun t _ => hev t)
      |>.mono fun s hs t => hs t (mem_univ t)
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hle : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s ≤ R i := eventually_all.2 fun i => Iic_mem_nhds (hR i)
  obtain ⟨s, ⟨hsep, hsR⟩, hs⟩ :=
    (((hsmall.and hle).filter_mono nhdsWithin_le_nhds).and hpos).exists
  have hball : ∀ i, ball (0 : ℂ) s ⊆ ball 0 (R i) := fun i => ball_subset_ball (hsR i)
  refine ⟨⟨s, hs, g, fun i => (hgc i).mono (prod_mono subset_rfl (hball i)), hg0,
    fun i t z hz => hgD i t z (hball i hz), fun t => ?_⟩⟩
  rintro ⟨i, v⟩ ⟨-, hv⟩ ⟨j, w⟩ ⟨-, hw⟩ h
  obtain rfl : i = j := by_contra fun hij =>
    hsep t i j hij v (ball_subset_closedBall hv) w (ball_subset_closedBall hw) h
  have := congrArg D h
  rw [hgD i t v (hball i hv), hgD i t w (hball i hw)] at this
  rw [add_left_cancel this]

end Canon

end
