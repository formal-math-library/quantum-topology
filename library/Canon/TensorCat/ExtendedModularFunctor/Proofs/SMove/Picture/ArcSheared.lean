/-
The quarters of the cup and of the cap after the shear.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabData

/-!
# Sheared arcs

A shear small against the margins of an arc piece leaves its square and its turn alone and moves
the free ends within their sides of the turn and of the coupon.  Stretched to the width of the
quarter `1/2 < y < 3/4` the sheared piece is an arc of a slab with the signs of a bent arc.

## Main results

* `BordismPresentation.ModularFunctor.IsArcPiece.exists_shearBound`: the bound and the two sets of
  conditions on the sheared piece.
-/

open CategoryTheory RibbonGraphB Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The derivative of a squeeze of the second coordinate. -/
theorem fderiv_sideMap (a b : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (sideMap a b) p v = (v.1, b * v.2.1, v.2.2) := by
  have h : HasFDerivAt (sideMap a b)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((b • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    hasFDerivAt_fst.prodMk ((((hasFDerivAt_fst).comp p hasFDerivAt_snd).const_mul b
      |>.const_add a).prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  rw [h.fderiv]
  rfl

/-- The inside of the slab of the cup, resp. of the cap, meets no cut. -/
theorem notMem_cutLevels {top : Bool} {T : ℝ} (hT : T ∈ Ioo (lowCut top) (highCut top)) :
    T ∉ cutLevels := by
  intro h
  simp only [cutLevels, Finset.mem_insert, Finset.mem_singleton] at h
  cases top <;>
    simp only [lowCut, highCut, if_true, if_false, Bool.false_eq_true, mem_Ioo] at hT <;>
    rcases h with rfl | rfl | rfl | rfl <;> linarith [hT.1, hT.2]

/-- Where a function vanishes only away from the cuts, small numbers separate its zeros from
them. -/
theorem eventually_away_cuts {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {T f : X → ℝ} (hT : ContinuousOn T K) (hf : ContinuousOn f K)
    (hne : ∀ t ∈ K, T t ∈ cutLevels → f t ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ K, (∀ l ∈ cutLevels, δ < |T t - l|) ∨ δ < |f t| := by
  have : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ l ∈ cutLevels, ∀ t ∈ K, δ < max |T t - l| |f t| := by
    refine (eventually_all_finset _).2 fun l hl => ?_
    obtain ⟨δ, hδ, hle⟩ := hK.exists_forall_le' (a := (0 : ℝ))
      (f := fun t => max |T t - l| |f t|)
      (continuous_max.comp_continuousOn ((hT.sub continuousOn_const).abs.prodMk hf.abs))
      fun t ht => by
        by_cases h : T t = l
        · exact lt_max_of_lt_right (abs_pos.2 (hne t ht (h ▸ hl)))
        · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 h))
    filter_upwards [eventually_lt_nhds hδ] with d hd t ht using hd.trans_le (hle t ht)
  filter_upwards [this] with δ hδ t ht
  by_cases h : δ < |f t|
  · exact Or.inr h
  · exact Or.inl fun l hl => (lt_max_iff.1 (hδ l hl t ht)).resolve_right h

namespace IsLineShear

variable {Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞} {δ : ℝ}

/-- Away from the cuts the shear is the identity. -/
theorem eventuallyEq_id (h : IsLineShear Φ δ) {p : ℝ × ℝ × ℝ}
    (hp : ∀ l ∈ cutLevels, δ < |p.2.2 - l|) : ⇑Φ =ᶠ[𝓝 p] id := by
  have : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ∀ l ∈ cutLevels, δ < |q.2.2 - l| :=
    (eventually_all_finset _).2 fun l hl =>
      ((continuous_snd.snd.sub continuous_const).abs).continuousAt.eventually_const_lt
        (hp l hl)
  exact this.mono fun q hq => h.away q fun l hl => (hq l hl).le

/-- The shear sends only the null vector to null. -/
theorem fderiv_ne_zero (h : IsLineShear Φ δ) (p : ℝ × ℝ × ℝ) {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    fderiv ℝ Φ p v ≠ 0 := fun e => hv <| by
  obtain ⟨e1, e3⟩ := h.fderiv_coords p v
  rw [e] at e1 e3
  have hv' : v = v.2.1 • (0, 1, 0) := by
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e3
    exact Prod.ext (by simp [← e1]) (Prod.ext (by simp) (by simp [← e3]))
  rw [hv', map_smul] at e
  rw [hv', (smul_eq_zero.1 e).resolve_right fun h0 => (h.fderiv_across_pos p).ne' (by simp [h0]),
    zero_smul]

end IsLineShear

variable {top : Bool} {a b : Fin 2 → ℝ} {γ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ} {Q : ℝ × ℝ → ℝ × ℝ × ℝ}
  {m : ℝ}

/-- **The margins of an arc piece.**  A small enough line shear which makes both free ends upright
carries the piece, stretched to its quarter, to an arc of a slab that is bent, and fixes the
square. -/
theorem IsArcPiece.exists_shearBound (h : IsArcPiece top a b γ ν Q m) :
    ∃ δ₀ > 0, ∀ (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞)
      (δ : ℝ), δ ≤ δ₀ → IsLineShear Φ δ →
      (∀ i, IsStraightenedAt Φ (γ i) (arcParam (a i) (b i) top)) →
      IsSlabArc top (if top then 0 else 1) (lowCut top) (highCut top) a b
          (fun i => sideMap (-2) 4 ∘ Φ ∘ γ i)
          (fun i t => fderiv ℝ (sideMap (-2) 4 ∘ Φ) (γ i t) (ν i t)) (sideMap (-2) 4 ∘ Q) ∧
        IsBentArc top a b (fun i => sideMap (-2) 4 ∘ Φ ∘ γ i) (sideMap (-2) 4 ∘ Q) m ∧
        ∀ q ∈ unitSquare, Φ (Q q) = Q q := by
  have hγc : ∀ i, ContinuousOn (γ i) (Icc (a i) (b i)) := fun i => by
    obtain ⟨U, -, hUs, hg, -⟩ := h.smooth_ribbon i
    exact hg.continuousOn.mono hUs
  have hγy : ∀ i, ContinuousOn (fun t => (γ i t).2.1) (Icc (a i) (b i)) := fun i =>
    (hγc i).snd.fst
  have hγT : ∀ i, ContinuousOn (fun t => (γ i t).2.2) (Icc (a i) (b i)) := fun i =>
    (hγc i).snd.snd
  have hfree : ∀ i, ∀ t ∈ Icc (a i) (b i), (γ i t).2.2 ∈ cutLevels →
      t = arcParam (a i) (b i) top := fun i t ht hT =>
    by_contra fun hne => notMem_cutLevels (h.inside i t ht hne) hT
  obtain ⟨hm₀, hm₁⟩ := h.turn_mem
  have hcm : 0 < outward top * (arcParam (a 0) (b 0) top - m) := by
    cases top <;> simp only [arcParam, outward, if_true, if_false, Bool.false_eq_true] <;> linarith
  have hcI : ∀ i t, arcParam (a i) (b i) t ∈ Icc (a i) (b i) := fun i t => by
    cases t
    · exact left_mem_Icc.2 (h.interval i).le
    · exact right_mem_Icc.2 (h.interval i).le
  -- the margins
  have hb : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (a 0) (b 0),
      (∀ l ∈ cutLevels, δ < |(γ 0 t).2.2 - l|) ∨ δ < |(γ 0 m).2.1 - (γ 0 t).2.1| :=
    eventually_away_cuts isCompact_Icc (hγT 0) (continuousOn_const.sub (hγy 0)) fun t ht hT e => by
      obtain rfl := hfree 0 t ht hT
      have := h.beside _ ht fun e' => by simp [e'] at hcm
      rw [e, mul_zero] at this
      exact lt_irrefl _ this
  have ha : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (a 1) (b 1), (∀ l ∈ cutLevels, δ < |(γ 1 t).2.2 - l|) ∨
      δ < |(γ 1 t).2.1 - (γ 1 (arcParam (a 1) (b 1) (!top))).2.1| :=
    eventually_away_cuts isCompact_Icc (hγT 1) ((hγy 1).sub continuousOn_const) fun t ht hT => by
      obtain rfl := hfree 1 t ht hT
      exact sub_ne_zero.2 h.after_end.ne'
  have hK : IsCompact (Icc (a 0) (b 0) ∩ {t | outward top * (t - m) ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (a 0) (b 0) ∩ {t | outward top * (t - m) ≤ 0},
      (∀ l ∈ cutLevels, δ < |(γ 0 t).2.2 - l|) ∨ δ < |(0 : ℝ)| :=
    eventually_away_cuts hK ((hγT 0).mono inter_subset_left) continuousOn_const fun t ht hT => by
      obtain rfl := hfree 0 t ht.1 hT
      exact absurd ht.2 (not_le.2 hcm)
  have hq : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ unitSquare,
      (∀ l ∈ cutLevels, δ < |(Q q).2.2 - l|) ∨ δ < |(0 : ℝ)| := by
    obtain ⟨V, -, hVs, hQ⟩ := h.smooth_square
    exact eventually_away_cuts (isCompact_Icc.prod isCompact_Icc)
      (hQ.continuousOn.mono hVs).snd.snd continuousOn_const fun q hq hT =>
        absurd hT (notMem_cutLevels (h.square_mem q hq).2)
  obtain ⟨δ₀, hδ₀, hall⟩ := Metric.eventually_nhds_iff.1 (((hb.and ha).and hs).and hq)
  refine ⟨δ₀ / 2, half_pos hδ₀, fun Φ δ hδ hΦ hst => ?_⟩
  have hδ0 : 0 < δ := (abs_nonneg _).trans_lt (hΦ.close 0)
  obtain ⟨⟨⟨hb, ha⟩, hs⟩, hq⟩ := hall (y := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    linarith)
  simp only [abs_zero, not_lt.2 hδ0.le, or_false] at hs hq
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := sideMap (-2) 4 ∘ Φ
  have hΦc : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hsc : ContDiff ℝ ∞ (sideMap (-2) 4) := contDiff_fst.prodMk
    ((contDiff_const.add (contDiff_const.mul contDiff_snd.fst)).prodMk contDiff_snd.snd)
  have hGc : ContDiff ℝ ∞ G := hsc.comp hΦc
  have hGd : ∀ p v, fderiv ℝ G p v = ((fderiv ℝ Φ p v).1, 4 * (fderiv ℝ Φ p v).2.1,
      (fderiv ℝ Φ p v).2.2) := fun p v => by
    rw [fderiv_comp p (differentiable_sideMap _ _ _) (hΦc.differentiable (by simp) p),
      ContinuousLinearMap.comp_apply, fderiv_sideMap]
  have hSinj : Function.Injective (sideMap (-2) 4) := fun p q e => by
    simp only [sideMap, Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext (by linarith [e.2.1]) e.2.2)
  have hGinj : Function.Injective G := hSinj.comp Φ.injective
  have hfix : ∀ q ∈ unitSquare, Φ (Q q) = Q q := fun q hq' =>
    (hΦ.eventuallyEq_id (hq q hq')).eq_of_nhds
  have hfixd : ∀ q ∈ unitSquare, ∀ v, fderiv ℝ Φ (Q q) v = v := fun q hq' v => by
    rw [(hΦ.eventuallyEq_id (hq q hq')).fderiv_eq, fderiv_id]
    rfl
  have hγd : ∀ i, ∀ t ∈ Icc (a i) (b i), DifferentiableAt ℝ (γ i) t := fun i t ht => by
    obtain ⟨U, hU, hUs, hg, -⟩ := h.smooth_ribbon i
    exact (hg.contDiffAt (hU.mem_nhds (hUs ht))).differentiableAt (by simp)
  have hd : ∀ i, ∀ t ∈ Icc (a i) (b i),
      deriv (sideMap (-2) 4 ∘ Φ ∘ γ i) t = fderiv ℝ G (γ i t) (deriv (γ i) t) := fun i t ht =>
    fderiv_comp_deriv (l := G) t (hGc.differentiable (by simp) _) (hγd i t ht)
  have hQd : ∀ q ∈ unitSquare, ∀ v, fderiv ℝ (sideMap (-2) 4 ∘ Q) q v =
      ((fderiv ℝ Q q v).1, 4 * (fderiv ℝ Q q v).2.1, (fderiv ℝ Q q v).2.2) := fun q hq' v => by
    obtain ⟨V, hV, hVs, hQ⟩ := h.smooth_square
    rw [fderiv_comp q (differentiable_sideMap _ _ _)
      ((hQ.contDiffAt (hV.mem_nhds (hVs hq'))).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, fderiv_sideMap]
  have hfree' : ∀ i, Φ (γ i (arcParam (a i) (b i) top)) = γ i (arcParam (a i) (b i) top) :=
    fun i => hΦ.level _ (by
      rw [h.face i]
      cases top <;> simp [cutLevels, lowCut, highCut, arcParam])
  refine ⟨⟨by cases top <;> simp [lowCut, highCut] <;> norm_num, h.interval, fun i => ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, h.turn_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfix⟩
  · obtain ⟨U, hU, hUs, hg, hn⟩ := h.smooth_ribbon i
    exact ⟨U, hU, hUs, hGc.comp_contDiffOn hg,
      ((hGc.fderiv_right (m := ∞) le_rfl).comp_contDiffOn hg).clm_apply hn⟩
  · obtain ⟨V, hV, hVs, hQ⟩ := h.smooth_square
    exact ⟨V, hV, hVs, hsc.comp_contDiffOn hQ⟩
  · intro i t ht
    show (Φ (γ i t)).1 = _
    rw [(hΦ.coords _).1]
    exact h.centred i t ht
  · intro i t ht
    rw [hd i t ht, hGd]
    intro e
    simp only [Prod.mk_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at e
    exact hΦ.fderiv_ne_zero _ (h.moving i t ht) (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  · intro i t ht
    show 0 < (fderiv ℝ G (γ i t) (ν i t)).1
    rw [hGd]
    show 0 < (fderiv ℝ Φ (γ i t) (ν i t)).1
    rw [(hΦ.fderiv_coords _ _).1]
    exact h.framed i t ht
  · exact fun i j t ht t' ht' e => h.injective i j t ht t' ht' (hGinj e)
  · intro i t ht q hq' e
    exact h.meets i t ht q hq' (Φ.injective ((hSinj e).trans (hfix q hq').symm))
  · exact hSinj.injOn.comp h.square_injective (mapsTo_univ _ _)
  · intro q hq' u v e
    rw [hQd q hq', hQd q hq'] at e
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at e
    exact h.square_immersion q hq' (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  · intro q hq'
    rw [hQd q hq']
    exact h.square_upward q hq'
  · intro q hq'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.square_mem q hq'
    refine ⟨⟨?_, ?_, ?_⟩, h3⟩
    · show (Q q).1 ∈ _
      rw [h.square_centred q hq']
      norm_num
    · show 0 < -2 + 4 * (Q q).2.1
      linarith
    · show -2 + 4 * (Q q).2.1 < 1
      linarith
  · intro i t ht
    have hlines : (1 / 2 : ℝ) ∈ dividingLines ∧ (3 / 4 : ℝ) ∈ dividingLines := by
      simp [dividingLines]
    obtain ⟨h1, h2⟩ := hΦ.mem_Ioo hlines.1 hlines.2 (h.place i t ht)
    show -2 + 4 * (Φ (γ i t)).2.1 ∈ _
    exact ⟨by linarith, by linarith⟩
  · intro i t ht hne
    show (Φ (γ i t)).2.2 ∈ _
    rw [(hΦ.coords _).2]
    exact h.inside i t ht hne
  · intro i
    show (Φ _).2.2 = _
    rw [(hΦ.coords _).2]
    exact h.face i
  · intro i
    refine ⟨?_, ?_⟩
    · rw [hd i _ (hcI i top), hGd]
      show (fderiv ℝ Φ _ _).2.2 ≠ 0
      rw [(hΦ.fderiv_coords _ _).2]
      exact (h.upright i).1
    · obtain ⟨U, hU, hUs, hg, -⟩ := h.smooth_ribbon i
      have hγe : ∀ᶠ t in 𝓝 (arcParam (a i) (b i) top), DifferentiableAt ℝ (γ i) t :=
        (hU.eventually_mem (hUs (hcI i top))).mono fun t ht =>
          (hg.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
      have hu := IsStraightenedAt.eventually_upright (S := univ) (hst i) hγe
        (by rw [nhdsWithin_univ]; exact (h.upright i).2.mono fun t ht => ht.2)
      rw [nhdsWithin_univ] at hu
      filter_upwards [hu] with t ht
      show -2 + 4 * (Φ (γ i t)).2.1 = -2 + 4 * (Φ _).2.1 ∧ (fderiv ℝ G _ _).2.1 = 0
      rw [hGd, hfree', ht.1]
      exact ⟨rfl, by simp [ht.2.2]⟩
  · intro i
    obtain ⟨x, hx, hQx, ⟨α, β, hβ, hvel⟩, hdet⟩ := h.attached i
    have hq' : (x, level (arcBase (if top then 0 else 1) i)) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self hx, level_mem_Icc _⟩
    refine ⟨x, hx, ?_, ⟨α, β, hβ, ?_⟩, ?_⟩
    · show sideMap (-2) 4 (Q _) = sideMap (-2) 4 (Φ _)
      rw [← hQx, hfix _ hq']
    · rw [hd i _ (hcI i _), hGd, hQd _ hq', hQd _ hq', ← hQx, hfixd _ hq']
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hvel ⊢
      exact ⟨hvel.1, by linear_combination (4 : ℝ) * hvel.2.1, hvel.2.2⟩
    · show 0 < det3 _ _ (fderiv ℝ G _ _)
      rw [hGd, hQd _ hq', hQd _ hq', ← hQx, hfixd _ hq']
      simp only [det3] at hdet ⊢
      linear_combination (4 : ℝ) * hdet
  · intro q hq'
    exact h.square_centred q hq'
  · show sideMap (-2) 4 (Φ _) = sideMap (-2) 4 (Q _)
    rw [h.attached₀, hfix _ (middle_mem_unitSquare (level_mem_Icc _))]
  · show sideMap (-2) 4 (Φ _) = sideMap (-2) 4 (Q _)
    rw [h.attached₁, hfix _ (middle_mem_unitSquare (level_mem_Icc _))]
  · intro t ht hne
    rw [hd 0 t ht, hGd]
    show 0 < _ * (fderiv ℝ Φ _ _).2.2
    rw [(hΦ.fderiv_coords _ _).2]
    exact h.turns t ht hne
  · have hm : m ∈ Icc (a 0) (b 0) := ⟨hm₀.le, hm₁.le⟩
    have hmK : m ∈ Icc (a 0) (b 0) ∩ {t | outward top * (t - m) ≤ 0} := ⟨hm, by simp⟩
    rw [hd 0 m hm, hGd, (hΦ.eventuallyEq_id (hs m hmK)).fderiv_eq, fderiv_id]
    show outward top * (4 * (deriv (γ 0) m).2.1) < 0
    linarith [h.across_turn]
  · intro t ht hne
    have hm : m ∈ Icc (a 0) (b 0) ∩ {t | outward top * (t - m) ≤ 0} :=
      ⟨⟨hm₀.le, hm₁.le⟩, by simp⟩
    show 0 < _ * ((-2 + 4 * (Φ (γ 0 m)).2.1) - (-2 + 4 * (Φ (γ 0 t)).2.1))
    rw [(hΦ.eventuallyEq_id (hs m hm)).eq_of_nhds, id_eq]
    have hold := h.beside t ht hne
    rcases hb t ht with hfar | hfar
    · rw [(hΦ.eventuallyEq_id hfar).eq_of_nhds, id_eq]
      linarith
    · have hclose := abs_lt.1 (hΦ.close (γ 0 t))
      rcases lt_trichotomy (outward top * (t - m)) 0 with hk | hk | hk
      · have hy : (γ 0 m).2.1 - (γ 0 t).2.1 < 0 := neg_of_mul_pos_right hold hk.le
        rw [abs_of_neg hy] at hfar
        exact mul_pos_of_neg_of_neg hk (by linarith)
      · rw [hk, zero_mul] at hold
        exact absurd hold (lt_irrefl _)
      · have hy : 0 < (γ 0 m).2.1 - (γ 0 t).2.1 := (pos_iff_pos_of_mul_pos hold).1 hk
        rw [abs_of_pos hy] at hfar
        exact mul_pos hk (by linarith)
  · intro t ht hside
    show -2 + 4 * (Φ (γ 0 t)).2.1 ≤ -2 + 4 * (Φ _).2.1
    rw [(hΦ.eventuallyEq_id (hs t ⟨ht, hside⟩)).eq_of_nhds, h.attached₀,
      hfix _ (middle_mem_unitSquare (level_mem_Icc _)), ← h.attached₀, id_eq]
    linarith [h.before₀ t ht hside]
  · intro t ht
    rw [hd 1 t ht, hGd]
    show 0 < (fderiv ℝ Φ _ _).2.2
    rw [(hΦ.fderiv_coords _ _).2]
    exact h.rises₁ t ht
  · intro t ht
    show -2 + 4 * (Φ _).2.1 ≤ -2 + 4 * (Φ (γ 1 t)).2.1
    rw [h.attached₁, hfix _ (middle_mem_unitSquare (level_mem_Icc _)), ← h.attached₁]
    have hold := h.after₁ t ht
    rcases ha t ht with hfar | hfar
    · rw [(hΦ.eventuallyEq_id hfar).eq_of_nhds, id_eq]
      linarith
    · have hclose := abs_lt.1 (hΦ.close (γ 1 t))
      rw [abs_of_nonneg (sub_nonneg.2 hold)] at hfar
      linarith
  · intro q hq'
    rw [hQd q hq', hQd q hq']
    obtain ⟨h1, h2, h3⟩ := h.square q hq'
    exact ⟨by simpa using h1, by simpa [mul_left_comm] using h2, h3⟩

end BordismPresentation.ModularFunctor

end
