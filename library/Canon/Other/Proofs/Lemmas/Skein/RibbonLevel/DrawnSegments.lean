import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Across
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnLayout
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnLevel

/-!
# Levels of a layout read on a chart

The segments that go on from a height lie one each on the strands of the chart there, so the
levels of the layout follow strands and its ends are those of the chart.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.follows`: segments follow their strands.
* `Canon.Skein.RibbonLevel.Layout.IsRead.endsAt_eq`: the ends above a height.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon} {ι : Type w}

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

/-- Every strand that goes on from a height carries a segment that goes on from it. -/
theorem IsRead.exists_across (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes)
    {p : ℝ} (hp : p ∈ Ico (-1 : ℝ) 1) {i : Fin C.size}
    (hi : C.lo i ≤ p ∧ p < C.hi i) : ∃ k : L.Across p, strand k.1 = i := by
  classical
  have hev : ∀ᶠ h in nhdsWithin p (Ioi p), h < C.hi i ∧ ∀ a, p < L.height a → h < L.height a :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hi.2)).and
      (Filter.eventually_all.2 fun a => Filter.eventually_imp_distrib_left.2 fun ha =>
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha))
  obtain ⟨h, ⟨hh, hbet⟩, hph⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨k, hk, rfl⟩ := hR.exists_reaches i h ⟨hi.1.trans_lt hph, hh⟩
  obtain ⟨h₁, h₂⟩ := (L.reaches_iff (hs k)).1 hk
  refine ⟨⟨k, ?_, (show p < h from hph).trans_le h₂⟩, rfl⟩
  obtain ⟨a, ha⟩ | ⟨j, hj⟩ := S.exists_eventNode_or_end (L.lowNode k)
  · rw [← ha, ← L.height_eq] at h₁ ⊢
    by_contra! hc
    exact (hbet a hc).not_ge h₁
  · rcases j with j | j
    · simpa [hj, pos] using hp.1
    · have := L.pos_lowNode_lt_highNode (hs k)
      have := hL.pos_mem_Icc (L.highNode k)
      simp [hj, pos] at *
      linarith

/-- Segments that go on through an interval without vertices and coupons follow their strands. -/
theorem IsRead.follows (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hD : L.IsFramedLeft)
    {σ : ι → Fin S.numSegments} (hσ : Function.Injective σ) {p q : ℝ} (hpq : p ≤ q)
    (reach : ∀ s ∈ Icc p q, ∀ i, L.Reaches (σ i) s)
    (free : ∀ s ∈ Icc p q, ∀ a, L.height a ≠ s) {e : ι → TangleEnd κ}
    (he : ∀ i, e i = L.segmentEnd (σ i)) {γ : ℝ → Level ι}
    (hγ : ∀ s ∈ Icc p q, ∀ i, γ s i = L.levelPoint (σ i) s s) {l : List (Fin C.size)}
    (hl : ∀ x, x ∈ l ↔ ∃ i, strand (σ i) = x) (hn : l.Nodup) :
    C.Follows (fun i => strand (σ i)) e γ p q l where
  injective i j h := hσ (hR.strand_injective hL (reach p (left_mem_Icc.2 hpq) i)
    (reach p (left_mem_Icc.2 hpq) j) (free p (left_mem_Icc.2 hpq)) h)
  range_eq := hl
  nodup := hn
  end_eq i := by rw [he, hR.strandEnd]
  continuousOn := continuousOn_pi.2 fun i =>
    (((L.continuous_levelPoint (σ i)).comp (continuous_id.prodMk continuous_id)).continuousOn).congr
      fun s hs => hγ s hs i
  isLevel s hs := ⟨fun i j h => hσ (hL.levelPoint_injective (reach s hs i) (reach s hs j)
      (free s hs) (by simpa [hγ s hs] using h)),
    fun i => by rw [hγ s hs]; exact hL.levelPoint_snd_ne_zero (reach s hs i) s⟩
  isLeft s hs i := by rw [hγ s hs, he]; exact hD.levelPoint_left (reach s hs i) s
  place s hs i := by rw [hγ s hs, hR.levelPoint_fst (reach s hs i)]; rfl

/-- The ends above a height are those of the strands there. -/
theorem IsRead.endsAt_eq (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes)
    (hD : L.IsFramedLeft) {p : ℝ} (hp : p ∈ Ico (-1 : ℝ) 1) (free : ∀ a, L.height a ≠ p)
    {l : List (Fin C.size)} (hn : l.Nodup) (hl : ∀ x, x ∈ l ↔ C.lo x ≤ p ∧ p < C.hi x) :
    L.endsAt p = levelEnds (C.endOn l) (C.levelOn l p) ∧
      (C.IsOrdered p l → L.endsAt p = l.map C.strandEnd) := by
  have hF : C.Follows (fun k : L.Across p => strand k.1) (L.acrossEnd p)
      (fun _ => L.acrossLevel p) p p l :=
    hR.follows hL hD Subtype.val_injective le_rfl
      (fun s hs' k => by obtain rfl := le_antisymm hs'.2 hs'.1; exact reaches_across k)
      (fun s hs' => by obtain rfl := le_antisymm hs'.2 hs'.1; exact free)
      (fun _ => rfl) (fun s hs' k => by obtain rfl := le_antisymm hs'.2 hs'.1; rfl)
      (fun x => by
        refine ⟨fun hx => hR.exists_across hL hs hp ((hl x).1 hx), fun ⟨k, hk⟩ => (hl x).2 ?_⟩
        exact hk ▸ ⟨(hR.lo_le k.1).trans k.2.1, k.2.2.trans_le (hR.le_hi k.1)⟩) hn
  refine ⟨?_, hF.levelEnds_eq (left_mem_Icc.2 le_rfl)⟩
  classical
  let σ : L.Across p ≃ {x // x ∈ l} := Equiv.ofBijective
    (fun k => ⟨strand k.1, (hF.range_eq _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' e => hF.injective (congrArg Subtype.val e),
      fun x => ((hF.range_eq x.1).1 x.2).imp fun _ hk => Subtype.ext hk⟩
  have hσ : ∀ k, (σ k).1 = strand k.1 := fun _ => rfl
  have hsub : ∀ x ∈ l, ContinuousOn (C.place x) (Icc p p) := fun x _ => by
    rw [Icc_self]; exact continuousOn_singleton _ _
  rw [← levelEnds_comp (C.endOn l) σ ((hF.levelOn hsub).isLevel p (left_mem_Icc.2 le_rfl))]
  have he : (fun k => C.endOn l (σ k)) = L.acrossEnd p := funext fun k => by
    rw [Chart.endOn, hσ, hR.strandEnd]; rfl
  rw [he]
  exact congrArg (List.map (L.acrossEnd p)) (listing_congr fun k k' => by
    simp [leftOf, hF.place p (left_mem_Icc.2 le_rfl), Chart.levelOn, hσ])

end Layout

end Canon.Skein.RibbonLevel

end
