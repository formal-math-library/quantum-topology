/-
The crossings of the ribbons with the cuts, straightened by one shear.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabData

/-!
# One shear for all crossings

The ribbons of the two halves cross the outer cuts at one parameter each, off the dividing lines,
and those of the middle the inner cuts.  An arbitrarily small line shear makes all of them upright
there.

## Main results

* `BordismPresentation.ModularFunctor.IsStraightenedAt.of_graph`: from a graph to a ribbon.
* `BordismPresentation.ModularFunctor.IsHalfData.exists_crossing`: the outer crossings.
* `BordismPresentation.ModularFunctor.exists_pictureShear`: the shear.
-/

open scoped ContDiff Manifold Topology
open Set Filter RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A ribbon along a straightened graph near a parameter is straightened there. -/
theorem IsStraightenedAt.of_graph {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {a : ℝ → ℝ} {l : ℝ}
    (h : IsStraightenedAt Φ (fun T => ((1 / 2 : ℝ), a T, T)) l) {γ : ℝ → ℝ × ℝ × ℝ} {c : ℝ}
    (hγ : ContinuousAt γ c) (hl : (γ c).2.2 = l)
    (hga : ∀ᶠ u in 𝓝 c, a (γ u).2.2 = (γ u).2.1) : IsStraightenedAt Φ γ c := by
  have hT : Tendsto (fun u => (γ u).2.2) (𝓝 c) (𝓝 l) := hl ▸ hγ.snd.snd.tendsto
  have hc : a l = (γ c).2.1 := hl ▸ hga.self_of_nhds
  filter_upwards [hT.eventually h, hga] with u hu hu' x
  have := hu x
  simp only [hu', hc] at this
  exact this

variable {top : Bool} {a b : Fin 3 → ℝ} {γ ν : Fin 3 → ℝ → ℝ × ℝ × ℝ}
  {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {x : Fin 3 → ℝ}

/-- The height of a ribbon of a half increases. -/
theorem IsHalfData.strictMonoOn (h : IsHalfData top a b γ ν κ x) (k : Fin 3) :
    StrictMonoOn (fun s => (γ k s).2.2) (Icc (a k) (b k)) := by
  obtain ⟨U, hU, hI, hg, -⟩ := h.smooth_ribbon k
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hg.continuousOn.mono hI).snd.snd
    fun s hs => ?_
  have hs' := interior_subset hs
  have hd : HasDerivAt (fun u => (γ k u).2.2) (deriv (γ k) s).2.2 s :=
    ((hg.contDiffAt (hU.mem_nhds (hI hs'))).differentiableAt (by simp)).hasDerivAt.snd.snd
  rw [hd.deriv]
  exact h.rises k s hs'

/-- **The outer crossings.** Each ribbon of a half meets the outer cut inside, to the side of the
coupon all of it beyond, off the dividing lines and in the order of the half. -/
theorem IsHalfData.exists_crossing (h : IsHalfData top a b γ ν κ x) :
    ∃ c : Fin 3 → ℝ, (∀ k, c k ∈ Ioo (a k) (b k)) ∧
      (∀ k, (γ k (c k)).2.2 = arcParam (lowCut top) (highCut top) (!top)) ∧
      (∀ k, (γ k (c k)).2.1 ∉ dividingLines) ∧ StrictMono fun k => (γ k (c k)).2.1 := by
  set l := arcParam (lowCut top) (highCut top) (!top) with hl
  have hend : ∀ k, (γ k (a k)).2.2 < l ∧ l < (γ k (b k)).2.2 := fun k => by
    have hq : (x k, level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self (h.mem k), level_mem_Icc top⟩
    have hκ := (h.square_outside _ hq).2
    rw [← h.attached k] at hκ
    have hf := h.face k
    cases top <;>
      simp only [arcParam, lowCut, highCut, outward, Bool.not_true, Bool.not_false, if_true,
        if_false, Bool.false_eq_true] at hκ hf hl ⊢ <;>
      constructor <;> linarith
  have hcr : ∀ k, ∃ c ∈ Ioo (a k) (b k), (γ k c).2.2 = l := fun k => by
    obtain ⟨U, -, hI, hg, -⟩ := h.smooth_ribbon k
    exact intermediate_value_Ioo (h.interval k).le (hg.continuousOn.mono hI).snd.snd (hend k)
  choose c hc hcl using hcr
  have hcl' : ∀ k, (γ k (c k)).2.2 ∈ Icc (lowCut top) (highCut top) := fun k => by
    rw [hcl k, hl]
    cases top <;> norm_num [arcParam, lowCut, highCut]
  have hord : StrictMono fun k => (γ k (c k)).2.1 := fun i j hij =>
    h.order i j hij _ (Ioo_subset_Icc_self (hc i)) _ (Ioo_subset_Icc_self (hc j))
      (by rw [hcl, hcl])
  refine ⟨c, hc, hcl, fun k => ?_, hord⟩
  obtain ⟨h0, h1⟩ := h.place k _ (Ioo_subset_Icc_self (hc k))
  have hl1 := h.left _ (Ioo_subset_Icc_self (hc 1)) (hcl' 1)
  have hr := h.right _ (Ioo_subset_Icc_self (hc 2)) (hcl' 2)
  have h01 : (γ 0 (c 0)).2.1 < (γ 1 (c 1)).2.1 := hord (by decide)
  simp only [dividingLines, Finset.mem_insert, Finset.mem_singleton, not_or]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1 ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> linarith

variable {a' b' : Fin 3 → ℝ} {γ' ν' : Fin 3 → ℝ → ℝ × ℝ × ℝ}
  {κ' : ℝ × ℝ → ℝ × ℝ × ℝ} {x' : Fin 3 → ℝ} {η : ℝ} {p : Fin 5 → ℝ → ℝ × ℝ} {w : Fin 5 → ℝ → ℝ}

/-- **One small shear straightens all crossings.** -/
theorem exists_pictureShear (hd : IsHalfData true a b γ ν κ x)
    (hu : IsHalfData false a' b' γ' ν' κ' x') (hm : IsMiddleData η p w)
    (hlines : ∀ i, ∀ l ∈ ({1 / 4, 1 / 2} : Set ℝ), (p i l).2 ∉ dividingLines)
    {c e : Fin 3 → ℝ} (hc : ∀ k, c k ∈ Ioo (a k) (b k))
    (hcl : ∀ k, (γ k (c k)).2.2 = 1 / 8) (hcy : ∀ k, (γ k (c k)).2.1 ∉ dividingLines)
    (hcm : StrictMono fun k => (γ k (c k)).2.1) (he : ∀ k, e k ∈ Ioo (a' k) (b' k))
    (hel : ∀ k, (γ' k (e k)).2.2 = 3 / 4) (hey : ∀ k, (γ' k (e k)).2.1 ∉ dividingLines)
    (hem : StrictMono fun k => (γ' k (e k)).2.1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞,
      IsLineShear Φ δ ∧
      (∀ i, ∀ l ∈ ({1 / 4, 1 / 2} : Set ℝ),
        IsStraightenedAt Φ (fun T => ((1 / 2 : ℝ), (p i T).2, T)) l) ∧
      (∀ k, IsStraightenedAt Φ (γ k) (c k)) ∧ ∀ k, IsStraightenedAt Φ (γ' k) (e k) := by
  obtain ⟨hη, hη'⟩ := hm.margin
  let g : Fin 5 ⊕ Fin 5 ⊕ Fin 3 ⊕ Fin 3 → ℝ → ℝ × ℝ × ℝ :=
    Sum.elim (fun i T => (1 / 2, (p i T).2, T))
      (Sum.elim (fun i T => (1 / 2, (p i T).2, T)) (Sum.elim γ γ'))
  let t : Fin 5 ⊕ Fin 5 ⊕ Fin 3 ⊕ Fin 3 → ℝ :=
    Sum.elim (fun _ => 1 / 4) (Sum.elim (fun _ => 1 / 2) (Sum.elim c e))
  have hp : ∀ i, ∀ l ∈ Ioo (1 / 4 - η) (1 / 2 + η), ∃ U ∈ 𝓝 l,
      ContDiffOn ℝ ∞ (fun T => ((1 / 2 : ℝ), (p i T).2, T)) U := fun i l hl =>
    ⟨_, Ioo_mem_nhds hl.1 hl.2, contDiffOn_const.prodMk ((hm.smooth i).1.snd.prodMk contDiffOn_id)⟩
  have hh : ∀ {a b : Fin 3 → ℝ} {γ ν : Fin 3 → ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
      {x : Fin 3 → ℝ} {top : Bool}, IsHalfData top a b γ ν κ x → ∀ {c : Fin 3 → ℝ} (k : Fin 3),
      c k ∈ Ioo (a k) (b k) → ∃ U ∈ 𝓝 (c k), ContDiffOn ℝ ∞ (γ k) U := fun h c k hk => by
    obtain ⟨U, hU, hI, hg, -⟩ := h.smooth_ribbon k
    exact ⟨U, hU.mem_nhds (hI (Ioo_subset_Icc_self hk)), hg⟩
  have hdg : ∀ i l, l ∈ Ioo (1 / 4 - η) (1 / 2 + η) →
      (deriv (fun T => ((1 / 2 : ℝ), (p i T).2, T)) l).2.2 = 1 := fun i l hl => by
    obtain ⟨U, hU, hg⟩ := hp i l hl
    have : HasDerivAt (fun T : ℝ => T) (deriv (fun T => ((1 / 2 : ℝ), (p i T).2, T)) l).2.2 l :=
      ((hg.contDiffAt hU).differentiableAt (by simp)).hasDerivAt.snd.snd
    exact this.unique (hasDerivAt_id l)
  have hlo : (1 / 4 : ℝ) ∈ Ioo (1 / 4 - η) (1 / 2 + η) := ⟨by linarith, by linarith⟩
  have hhi : (1 / 2 : ℝ) ∈ Ioo (1 / 4 - η) (1 / 2 + η) := ⟨by linarith, by linarith⟩
  refine (exists_lineShear g t ?_ ?_ ?_ ?_ ?_ hδ).elim fun Φ ⟨hΦ, hs⟩ => ?_
  · rintro (i | i | k | k)
    exacts [hp i _ hlo, hp i _ hhi, hh hd k (hc k), hh hu k (he k)]
  · rintro (i | i | k | k)
    · exact (hdg i _ hlo).trans_ne one_ne_zero
    · exact (hdg i _ hhi).trans_ne one_ne_zero
    · exact (hd.rises k _ (Ioo_subset_Icc_self (hc k))).ne'
    · exact (hu.rises k _ (Ioo_subset_Icc_self (he k))).ne'
  · rintro (i | i | k | k) <;> simp [g, t, cutLevels, hcl, hel]
  · rintro (i | i | k | k)
    exacts [hlines i _ (Or.inl rfl), hlines i _ (Or.inr rfl), hcy k, hey k]
  · have hlow := (hm.order_low (1 / 4) ⟨by linarith, by linarith⟩).injective
    have hhigh : Function.Injective fun i => (p i (1 / 2)).2 := fun i j hij => by
      obtain ⟨i', rfl⟩ := (show Function.Surjective (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) by decide) i
      obtain ⟨j', rfl⟩ := (show Function.Surjective (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) by decide) j
      exact congrArg _ ((hm.order_high (1 / 2) ⟨by linarith, by linarith⟩).injective hij)
    rintro (i | i | k | k) (j | j | l | l) hT hne <;> simp only [g, t, Sum.elim_inl, Sum.elim_inr,
      hcl, hel] at hT ⊢ <;> first
      | exact fun h => hne (congrArg _ (hlow h))
      | exact fun h => hne (congrArg _ (congrArg _ (hhigh h)))
      | exact fun h => hne (congrArg _ (congrArg _ (congrArg _ (hcm.injective h))))
      | exact fun h => hne (congrArg _ (congrArg _ (congrArg _ (hem.injective h))))
      | (exfalso; norm_num at hT)
  · exact ⟨Φ, hΦ, fun i l hl => by
      rcases hl with rfl | hl
      · exact hs (.inl i)
      · rw [mem_singleton_iff.1 hl]
        exact hs (.inr (.inl i)), fun k => hs (.inr (.inr (.inl k))),
      fun k => hs (.inr (.inr (.inr k)))⟩

end BordismPresentation.ModularFunctor

end
