import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WindowFamily

/-!
# Interchange of events that are not joined

When two vertices or coupons that no segment joins pass each other in height, every window round
their common height that is short enough is tight for all times near enough, so the two slabs in
the one order slide into those in the other.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsFamily.eventually_isTightWindow`: short windows are tight.
* `Canon.Skein.RibbonLevel.Layout.IsFamily.eventually_isPairSlide_interchange`: the interchange.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L : ℝ → Layout S} (hF : IsFamily L) (hL : ∀ t, (L t).IsAdmissible)
include hF hL

/-- The edges of two stretches of time make the edge of both. -/
theorem IsFamily.wordIsotopic_edgeWord_between {t₀ t₁ t₂ s : ℝ} (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ ≤ t₂)
    (hs : -1 ≤ s) (hs' : s < 1) (hfree : ∀ t ∈ Icc t₀ t₂, ∀ c, (L t).height c ≠ s) :
    WordIsotopic ((L t₀).endsAt s) ((L t₂).endsAt s)
      (edgeWord (Layout.between L t₀ t₁) (fun _ => s) ++
        edgeWord (Layout.between L t₁ t₂) fun _ => s)
      (edgeWord (Layout.between L t₀ t₂) fun _ => s) := by
  have h₀₂ := h₀₁.trans h₁₂
  set G := Layout.between L t₀ t₂ with hG
  have free : ∀ {x y}, x ≤ y → t₀ ≤ x → y ≤ t₂ → ∀ u c,
      (Layout.between L x y u).height c ≠ s := fun {x y} hxy hx hy u c => by
    obtain ⟨t, ht, e⟩ := between_eq L hxy u
    rw [e]
    exact hfree t ⟨hx.trans ht.1, ht.2.trans hy⟩ c
  have band : ∀ {x y}, x ≤ y → t₀ ≤ x → y ≤ t₂ → ∀ k u,
      ((Layout.between L x y 0).pos ((Layout.between L x y 0).lowNode k) 1 ≤ s ∧
        s < (Layout.between L x y 0).pos ((Layout.between L x y 0).highNode k) 1) ↔
      ((Layout.between L x y u).pos ((Layout.between L x y u).lowNode k) 1 ≤ s ∧
        s < (Layout.between L x y u).pos ((Layout.between L x y u).highNode k) 1) :=
    fun {x y} hxy hx hy k u => (hF.between (t₀ := x) (t₁ := y)).across_iff_of_free hs hs'
      (fun u c hc => free hxy hx hy u c (le_antisymm hc.2 hc.1)) (left_mem_Icc.2 le_rfl) k u
  have at01 := fun k => band h₀₁ le_rfl h₁₂ k 1
  simp only [between_zero, between_one] at at01
  let γ : ℝ → Level ((L t₀).Across s) := fun t k => (L t).levelPoint k.1 s s
  have hin : ∀ t ∈ Icc t₀ t₂, ∀ k,
      ((L t₀).pos ((L t₀).lowNode k) 1 ≤ s ∧ s < (L t₀).pos ((L t₀).highNode k) 1) ↔
        ((L t).pos ((L t).lowNode k) 1 ≤ s ∧ s < (L t).pos ((L t).highNode k) 1) := fun t ht k => by
    have := band (x := t₀) (y := t) ht.1 le_rfl ht.2 k 1
    simpa using this
  have hk : ∀ (k : (L t₀).Across s), ∀ t ∈ Icc t₀ t₂, (L t).dir k.1 1 ≠ 0 := fun k t ht =>
    dir_ne_zero_across (L := L t) ⟨k.1, (hin t ht k.1).1 k.2⟩
  have cγ : ContinuousOn γ (Icc t₀ t₂) := by
    refine continuousOn_pi.2 fun k => ?_
    have hc := (hF.comp (φ := fun t => max t₀ (min t t₂)) (by fun_prop)).continuous_levelPoint
      (k := k.1) (fun t => hk k _ ⟨le_max_left _ _, max_le h₀₂ (min_le_right _ _)⟩)
      (τ := id) continuous_id (continuous_const (y := s)) (continuous_const (y := s))
    exact hc.continuousOn.congr fun t ht => by simp [γ, max_eq_right ht.1, min_eq_left ht.2]
  have lγ : ∀ t ∈ Icc t₀ t₂, IsLevel (γ t) := fun t ht =>
    have hl := (hL t).isLevel_acrossLevel (hfree t ht)
    ⟨fun k k' e => Subtype.ext (Subtype.mk.inj (hl.1
      (a₁ := ⟨k.1, (hin t ht k.1).1 k.2⟩) (a₂ := ⟨k'.1, (hin t ht k'.1).1 k'.2⟩) e)),
      fun k => hl.2 ⟨k.1, (hin t ht k.1).1 k.2⟩⟩
  -- one stretch
  have part : ∀ x y, x ≤ y → t₀ ≤ x → y ≤ t₂ →
      WordIsotopic ((L x).endsAt s) ((L y).endsAt s)
        (levelWord ((L t₀).acrossEnd s) γ x y)
        (edgeWord (Layout.between L x y) fun _ => s) := fun x y hxy hx hy => by
    have hsub : Icc x y ⊆ Icc t₀ t₂ := Icc_subset_Icc hx hy
    let ρ : (L t₀).Across s ≃ (Layout.between L x y 0).Across s :=
      Equiv.subtypeEquivRight fun k => by
        simpa using hin x (hsub (left_mem_Icc.2 hxy)) k
    have hval : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : (L t₀).Across s,
        (Layout.between L x y u).levelPoint (ρ k).1 s s = γ (x + u * (y - x)) k := fun u hu k => by
      simp [γ, ρ, Layout.between, hu.1, hu.2]
      rfl
    have he : (fun k => (Layout.between L x y 0).acrossEnd s (ρ k)) = (L t₀).acrossEnd s :=
      funext fun k => by
        have := (hF.comp (φ := fun t => max t₀ (min t t₂)) (by fun_prop)).segmentEnd_eq
          (k := k.1) (fun t => hk k _ ⟨le_max_left _ _, max_le h₀₂ (min_le_right _ _)⟩)
        have e₀ := this x
        have e₁ := this t₀
        simp only [max_eq_right hx, min_eq_left (hxy.trans hy), max_self, min_eq_left h₀₂] at e₀ e₁
        simp [ρ, acrossEnd, e₀.trans e₁.symm]
    obtain ⟨hends, k₁⟩ := (hF.between (t₀ := x) (t₁ := y)).wordIsotopic_edge (fun _ => hL _)
      (p := fun _ => s) continuous_const ρ he
      (γ := fun u => γ (x + u * (y - x))) hval (band hxy hx hy) (free hxy hx hy)
    have k₂ := wordIsotopic_levelWord_comp (Coupon := Coupon) (e := (L t₀).acrossEnd s) (γ := γ)
      (φ := fun u : ℝ => x + u * (y - x)) zero_le_one (by fun_prop)
      (fun a _ b _ hab => by simp only; nlinarith)
      (cγ.mono (by simpa using hsub)) fun t ht => lγ t (hsub (by simpa using ht))
    rw [hends 0 (left_mem_Icc.2 zero_le_one), hends 1 (right_mem_Icc.2 zero_le_one)] at k₁
    have ex := hends 0 (left_mem_Icc.2 zero_le_one)
    have ey := hends 1 (right_mem_Icc.2 zero_le_one)
    simp only [between_zero, between_one, zero_mul, add_zero, one_mul, add_sub_cancel]
      at k₁ k₂ ex ey
    exact (k₂.cast ex ey).symm.trans k₁
  have e₂ := (wordIsotopic_levelWord_append (Coupon := Coupon) (e := (L t₀).acrossEnd s) h₀₁ h₁₂
    cγ lγ).cast (s' := (L t₀).endsAt s) (t' := (L t₂).endsAt s) ?_ ?_
  · exact ((part t₀ t₁ h₀₁ le_rfl h₁₂).symm.append (part t₁ t₂ h₁₂ h₀₁ le_rfl).symm).trans
      (e₂.trans (part t₀ t₂ h₀₂ le_rfl le_rfl))
  all_goals
    have hp := (part t₀ t₂ h₀₂ le_rfl le_rfl).isPath_left
    have hq := isPath_levelWord (Coupon := Coupon) (e := (L t₀).acrossEnd s) h₀₂ cγ lγ
  · rfl
  · exact hq.tgt_unique hp

/-- Short windows round two meeting events that are not joined are tight near the meeting time,
with the segments through their common height passing. -/
theorem IsFamily.eventually_isTightWindow {a b : S.EventNode} {τ : ℝ} (hm : (L τ).IsMeeting a b)
    (hj : ∀ k i, S.node k i = Shape.eventNode a → S.node k (!i) ≠ Shape.eventNode b) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      (L t).IsTightWindow a b ((L τ).height a - w) ((L τ).height a + w) ∧
        (L t).IsPassing (Subtype.val : (L τ).Crossing ((L τ).height a) → Fin S.numSegments)
          ((L τ).height a - w) ((L τ).height a + w) := by
  classical
  set h := (L τ).height a with hh
  have hmem := (hL τ).height_mem a
  have hv : ∀ c, (c = a ∨ c = b) → (L τ).height c = h := fun c hc => by
    rcases hc with rfl | rfl
    exacts [rfl, hm.height_eq.symm]
  -- nodes off the common height
  have off : ∀ n : S.Node, n ≠ Shape.eventNode a → n ≠ Shape.eventNode b →
      (L τ).pos n 1 ≠ h := fun n ha hb => by
    obtain ⟨c, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
    · rw [← height_eq]
      exact hm.height_ne (fun e => ha (by rw [e])) fun e => hb (by rw [e])
    · rcases i with i | i <;> simp only [pos] <;> simp <;> linarith [hmem.1, hmem.2]
  have other : ∀ k i c, (c = a ∨ c = b) → S.node k i = Shape.eventNode c →
      (L τ).pos (S.node k (!i)) 1 ≠ h := fun k i c hc hk => by
    have hne : S.node k (!i) ≠ Shape.eventNode c := fun e => by
      simpa using (hL τ).end_unique (e.trans hk.symm)
    rcases hc with rfl | rfl
    · exact off _ hne (hj k i hk)
    · refine off _ (fun e => hj k (!i) e ?_) hne
      simpa using hk
  let rel : Fin S.numSegments → Prop := fun k =>
    ((L τ).pos (S.node k false) 1 - h) * ((L τ).pos (S.node k true) 1 - h) < 0 ∨
      ∃ i, ∃ c : {c // c = a ∨ c = b}, S.node k i = Shape.eventNode c.1
  have slopedτ : ∀ k, rel k → (L τ).dir k 1 ≠ 0 := fun k hk hd => by
    rw [dir_apply_one, sub_eq_zero] at hd
    rcases hk with hk | ⟨i, ⟨c, hc⟩, hk⟩
    · rw [hd] at hk
      exact hk.not_ge (mul_self_nonneg _)
    · refine other k i c hc hk ?_
      rw [← hv c hc, height_eq, ← hk]
      cases i
      exacts [hd, hd.symm]
  have contPos : ∀ n, Continuous fun t => (L t).pos n 1 := fun n =>
    (PiLp.continuous_apply 2 _ 1).comp (hF.continuous_pos n)
  have sloped : ∀ᶠ t in 𝓝 τ, ∀ k, rel k → (L t).dir k 1 ≠ 0 := eventually_all.2 fun k => by
    by_cases hk : rel k
    · filter_upwards [(((PiLp.continuous_apply 2 _ 1).comp (hF.continuous_dir k)).continuousAt
        (x := τ)).eventually_ne (slopedτ k hk)] with t ht _ using ht
    · exact .of_forall fun t h' => absurd h' hk
  obtain ⟨r, hr, hslope⟩ := Metric.eventually_nhds_iff.1 sloped
  set clamp : ℝ → ℝ := fun t => max (τ - r / 2) (min t (τ + r / 2)) with hclamp
  have cclamp : Continuous clamp := by fun_prop
  set G : ℝ → Layout S := fun t => L (clamp t) with hGdef
  have hG : IsFamily G := hF.comp cclamp
  have hk : ∀ k, rel k → ∀ t, (G t).dir k 1 ≠ 0 := fun k hk t => hslope (by
    rw [Real.dist_eq, abs_lt]
    have h₁ : τ - r / 2 ≤ clamp t := le_max_left _ _
    have h₂ : clamp t ≤ τ + r / 2 := max_le (by linarith) (min_le_right _ _)
    constructor <;> linarith) k hk
  have eG : ∀ᶠ t in 𝓝 τ, G t = L t := by
    filter_upwards [Icc_mem_nhds (show τ - r / 2 < τ by linarith) (show τ < τ + r / 2 by linarith)]
      with t ht
    simp [hGdef, hclamp, ht.1, ht.2]
  have Gτ : G τ = L τ := by
    simp only [hGdef, hclamp]
    rw [min_eq_left (by linarith : τ ≤ τ + r / 2), max_eq_right (by linarith : τ - r / 2 ≤ τ)]
  have Gpos : ∀ n, Continuous fun t => (G t).pos n 1 := fun n => (contPos n).comp cclamp
  -- a strict inequality that holds for short windows at the meeting time holds near it
  have lift : ∀ {A B : ℝ → ℝ → ℝ}, (∀ w, Continuous fun t => A t w) →
      (∀ w, Continuous fun t => B t w) → Continuous (A τ) → Continuous (B τ) → A τ 0 < B τ 0 →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 τ, A t w < B t w := fun hA hB hA' hB' h0 => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt hA' hB').mem_nhds h0)] with w hw
    exact (isOpen_lt (hA w) (hB w)).mem_nhds hw
  have cwin : Continuous fun w : ℝ => h - w := by fun_prop
  -- the places of the other nodes
  have side : ∀ n : {n : S.Node // (L τ).pos n 1 ≠ h}, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ((L τ).pos n.1 1 < h → (G t).pos n.1 1 < h - w) ∧
        (h < (L τ).pos n.1 1 → h + w < (G t).pos n.1 1) := fun n => by
    rcases lt_or_gt_of_ne n.2 with hlt | hlt
    · filter_upwards [lift (A := fun t _ => (G t).pos n.1 1) (B := fun _ w => h - w)
        (fun _ => Gpos _) (fun _ => continuous_const) continuous_const cwin
        (by simpa [Gτ] using hlt)] with w hw
      filter_upwards [hw] with t ht
      exact ⟨fun _ => ht, fun h' => absurd hlt h'.not_gt⟩
    · filter_upwards [lift (A := fun _ w => h + w) (B := fun t _ => (G t).pos n.1 1)
        (fun _ => continuous_const) (fun _ => Gpos _) (by fun_prop) continuous_const
        (by simpa [Gτ] using hlt)] with w hw
      filter_upwards [hw] with t ht
      exact ⟨fun h' => absurd hlt h'.not_gt, fun _ => ht⟩
  have inside : ∀ c : {c // c = a ∨ c = b}, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      h - w < (G t).height c.1 ∧ (G t).height c.1 < h + w := fun c => by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with w (hw : 0 < w)
    exact (isOpen_Ioo.preimage (hG.continuous_height c.1)).mem_nhds
      (by simp [Gτ, hv c.1 c.2, hw])
  -- the distances
  let sl : Fin S.numSegments → ℝ → ℝ := fun k t => ‖slope ((G t).dir k)‖
  have csl : ∀ k, rel k → Continuous (sl k) := fun k hk' =>
    (hG.continuous_slope (hk k hk')).norm
  let cen : S.EventNode → ℝ → ℝ × ℝ := fun c t => planeCoords ((G t).pos (Shape.eventNode c))
  have ccen : ∀ c, Continuous (cen c) := fun c =>
    continuous_planeCoords.comp (hG.continuous_pos _)
  have cwidth : Continuous fun w : ℝ => h + w - (h - w) := by fun_prop
  have far : ∀ k k' : (L τ).Crossing h, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 τ, k ≠ k' →
      (h + w - (h - w)) * (8 * (sl k.1 t + sl k'.1 t)) <
        ‖((G t).levelPoint k.1 (h - w) (h - w)).1 -
          ((G t).levelPoint k'.1 (h - w) (h - w)).1‖ := fun k k' => by
    by_cases hne : k = k'
    · exact .of_forall fun w => .of_forall fun t h' => absurd hne h'
    have r₁ := fun w : ℝ => hG.continuous_levelPoint (hk k.1 (.inl k.2)) continuous_id
      (continuous_const (y := h - w)) (continuous_const (y := h - w))
    have r₂ := fun w : ℝ => hG.continuous_levelPoint (hk k'.1 (.inl k'.2)) continuous_id
      (continuous_const (y := h - w)) (continuous_const (y := h - w))
    filter_upwards [lift (A := fun t w => (h + w - (h - w)) * (8 * (sl k.1 t + sl k'.1 t)))
      (B := fun t w => ‖((G t).levelPoint k.1 (h - w) (h - w)).1 -
        ((G t).levelPoint k'.1 (h - w) (h - w)).1‖)
      (fun w => continuous_const.mul (continuous_const.mul
        ((csl _ (.inl k.2)).add (csl _ (.inl k'.2)))))
      (fun w => ((r₁ w).fst.sub (r₂ w).fst).norm) (cwidth.mul continuous_const)
      (((((G τ).continuous_levelPoint k.1).comp (cwin.prodMk cwin)).fst.sub
        (((G τ).continuous_levelPoint k'.1).comp (cwin.prodMk cwin)).fst).norm)
      (by
        simp only [sub_zero, add_zero, sub_self, zero_mul]
        rw [norm_pos_iff, sub_ne_zero, Gτ]
        exact fun e => hne ((hL τ).eq_of_crossing k k' e))] with w hw
    filter_upwards [hw] with t ht _ using ht
  have farC : ∀ (k : (L τ).Crossing h) (c : {c // c = a ∨ c = b}) (k' : Fin S.numSegments)
      (i : Bool), ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 τ, S.node k' i = Shape.eventNode c.1 →
      (h + w - (h - w)) * (8 * (sl k.1 t + sl k' t)) <
        ‖((G t).levelPoint k.1 ((G t).height c.1) ((G t).height c.1)).1 - cen c.1 t‖ :=
    fun k c k' i => by
    by_cases hk' : S.node k' i = Shape.eventNode c.1
    · have hc := hG.continuous_height c.1
      filter_upwards [lift (A := fun t w => (h + w - (h - w)) * (8 * (sl k.1 t + sl k' t)))
        (B := fun t _ => ‖((G t).levelPoint k.1 ((G t).height c.1)
            ((G t).height c.1)).1 - cen c.1 t‖)
        (fun w => continuous_const.mul (continuous_const.mul
          ((csl _ (.inl k.2)).add (csl _ (.inr ⟨i, c, hk'⟩)))))
        (fun w => (((hG.continuous_levelPoint (hk k.1 (.inl k.2)) continuous_id hc hc).fst.sub
          (ccen c.1))).norm) (cwidth.mul continuous_const) continuous_const
        (by
          simp only [sub_zero, add_zero, sub_self, zero_mul]
          rw [norm_pos_iff, sub_ne_zero]
          simp only [cen, Gτ]
          exact (hL τ).levelPoint_ne_centre c.1 ⟨k.1, by rw [hv c.1 c.2]; exact k.2⟩ _)] with w hw
      filter_upwards [hw] with t ht _ using ht
    · exact .of_forall fun w => .of_forall fun t h' => absurd h' hk'
  have hne0 : cen a τ ≠ cen b τ := fun e => hm.ne (by
    have := (hL τ).pos_injective (eq_of_planeCoords_eq (by simpa [cen, Gτ] using e)
      (by rw [← height_eq, ← height_eq, hm.height_eq]))
    rcases a with v | c <;> rcases b with v' | c' <;> simp [Shape.eventNode]
        at this <;> simp [this])
  have farCC : ∀ (k : Fin S.numSegments) (i : Bool) (c : {c // c = a ∨ c = b}),
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 τ, S.node k i = Shape.eventNode c.1 →
        (h + w - (h - w)) * (32 * sl k t) < ‖cen a t - cen b t‖ := fun k i c => by
    by_cases hk' : S.node k i = Shape.eventNode c.1
    · filter_upwards [lift (A := fun t w => (h + w - (h - w)) * (32 * sl k t))
        (B := fun t _ => ‖cen a t - cen b t‖)
        (fun w => continuous_const.mul (continuous_const.mul (csl _ (.inr ⟨i, c, hk'⟩))))
        (fun w => ((ccen a).sub (ccen b)).norm) (cwidth.mul continuous_const) continuous_const
        (by
          simp only [sub_zero, add_zero, sub_self, zero_mul]
          exact norm_pos_iff.2 (sub_ne_zero.2 hne0))] with w hw
      filter_upwards [hw] with t ht _ using ht
    · exact .of_forall fun w => .of_forall fun t h' => absurd h' hk'
  have apart : ∀ᶠ t in 𝓝 τ, cen a t ≠ cen b t :=
    (((ccen a).sub (ccen b)).continuousAt.eventually_ne (sub_ne_zero.2 hne0)).mono
      fun t ht => sub_ne_zero.1 ht
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < h + 1 by linarith [hmem.1])),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < 1 - h by linarith [hmem.2])),
    eventually_all.2 side, eventually_all.2 inside,
    eventually_all.2 fun k => eventually_all.2 (far k),
    eventually_all.2 fun k => eventually_all.2 fun c => eventually_all.2 fun k' =>
      eventually_all.2 (farC k c k'),
    eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 (farCC k i)]
    with w (hw : 0 < w) (hlo : w < h + 1) (hhi : w < 1 - h) hside hin hfar hfarC hfarCC
  filter_upwards [eG, apart, eventually_all.2 hside, eventually_all.2 hin,
    eventually_all.2 fun k => eventually_all.2 (hfar k),
    eventually_all.2 fun k => eventually_all.2 fun c => eventually_all.2 fun k' =>
      eventually_all.2 (hfarC k c k'),
    eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 (hfarCC k i)]
    with t et hne hs hi hf hfC hfCC
  simp only [sl, cen, et] at hne hs hi hf hfC hfCC
  have ha := hi ⟨a, .inl rfl⟩
  have hb := hi ⟨b, .inr rfl⟩
  -- the segments through the window are those through the common height
  have through : ∀ k, (L t).Through (h - w) (h + w) k ↔
      ((L τ).pos (S.node k false) 1 - h) * ((L τ).pos (S.node k true) 1 - h) < 0 := by
    intro k
    constructor
    · intro hT
      have hd : (L t).dir k 1 ≠ 0 := fun e => by
        have := hT.1.trans_lt ((show h - w < h + w by linarith).trans_le hT.2)
        simp [lowNode, highNode, e] at this
      have outside : ∀ n, n = (L t).lowNode k ∨ n = (L t).highNode k →
          (L τ).pos n 1 ≠ h ∧ ((L t).pos n 1 ≤ h - w ↔ (L τ).pos n 1 < h) := fun n hn => by
        have hn' : (L t).pos n 1 ≤ h - w ∨ h + w ≤ (L t).pos n 1 := by
          rcases hn with rfl | rfl
          exacts [.inl hT.1, .inr hT.2]
        have hne : (L τ).pos n 1 ≠ h := by
          refine off n (fun e => ?_) fun e => ?_ <;> rw [e, ← height_eq] at hn' <;>
            rcases hn' with h' | h' <;> linarith
        refine ⟨hne, fun h' => hne.lt_or_gt.resolve_right fun hgt => ?_, fun h' => ?_⟩
        · linarith [(hs ⟨n, hne⟩).2 hgt]
        · exact ((hs ⟨n, hne⟩).1 h').le
      obtain ⟨l₁, l₂⟩ := outside _ (.inl rfl)
      obtain ⟨g₁, g₂⟩ := outside _ (.inr rfl)
      have hl := l₂.1 hT.1
      have hg : h < (L τ).pos ((L t).highNode k) 1 := g₁.lt_or_gt.resolve_left fun h' => by
        linarith [g₂.2 h', hT.2]
      rcases (L t).nodes_cases k hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁]
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    · intro hc
      have hne : ∀ i, (L τ).pos (S.node k i) 1 ≠ h := fun i e => by
        cases i <;> simp [e] at hc
      have s₀ := hs ⟨_, hne false⟩
      have s₁ := hs ⟨_, hne true⟩
      rcases mul_neg_iff.1 hc with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · have e₀ := s₀.2 (by linarith)
        have e₁ := s₁.1 (by linarith)
        have hd : (L t).dir k 1 < 0 := by rw [dir_apply_one]; linarith
        simp only [Through, lowNode, highNode, hd, hd.not_gt, decide_true, decide_false]
        exact ⟨e₁.le, e₀.le⟩
      · have e₀ := s₀.1 (by linarith)
        have e₁ := s₁.2 (by linarith)
        have hd : 0 < (L t).dir k 1 := by rw [dir_apply_one]; linarith
        simp only [Through, lowNode, highNode, hd, hd.not_gt, decide_true, decide_false]
        exact ⟨e₀.le, e₁.le⟩
  refine ⟨⟨by linarith, by linarith, ha, hb, fun c hc => ?_, hj, hne,
    fun k k' hkT hkT' hne' => ?_, fun k hkT c hc k' i hk' => ?_, fun k i c hc hk' => ?_⟩,
    Subtype.val_injective, fun k => ⟨fun hT => ⟨⟨k, (through k).1 hT⟩, rfl⟩, ?_⟩⟩
  · by_contra! hne'
    have h' := hm.height_ne hne'.1 hne'.2
    rw [height_eq] at h'
    rw [height_eq] at hc
    rcases lt_or_gt_of_ne h' with h'' | h''
    · linarith [(hs ⟨_, h'⟩).1 h'', hc.1]
    · linarith [(hs ⟨_, h'⟩).2 h'', hc.2]
  · exact hf ⟨k, (through k).1 hkT⟩ ⟨k', (through k').1 hkT'⟩ fun e => hne' (congrArg Subtype.val e)
  · exact hfC ⟨k, (through k).1 hkT⟩ ⟨c, hc⟩ k' i hk'
  · exact hfCC k i ⟨c, hc⟩ hk'
  · rintro ⟨k', rfl⟩
    exact (through _).2 k'.2

/-- Two events that are not joined interchange when they pass in height. -/
theorem IsFamily.eventually_isPairSlide_interchange {a b : S.EventNode} {τ : ℝ}
    (hm : (L τ).IsMeeting a b)
    (hj : ∀ k i, S.node k i = Shape.eventNode a → S.node k (!i) ≠ Shape.eventNode b) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 (τ, τ), x.1 < τ → τ < x.2 →
      (∀ t ∈ Ico x.1 τ, (L t).height a < (L t).height b) →
      (∀ t ∈ Ioc τ x.2, (L t).height b < (L t).height a) →
        IsPairSlide L a b x.1 x.2 ((L τ).height a - w) ((L τ).height a + w) := by
  set h := (L τ).height a with hh
  filter_upwards [hF.eventually_isTightWindow hL hm hj,
      eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with w htight (hw : 0 < w)
  have near : ∀ᶠ t in 𝓝 τ, |(L t).height a - h| < w / 2 ∧ |(L t).height b - h| < w / 2 :=
    (((hF.continuous_height a).sub continuous_const).abs.continuousAt.eventually
      (Iio_mem_nhds (by simp [hw]))).and
      (((hF.continuous_height b).sub continuous_const).abs.continuousAt.eventually
      (Iio_mem_nhds (by simp [← hm.height_eq, hw])))
  obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.1 (htight.and near)
  filter_upwards [(continuous_fst.tendsto (τ, τ)).eventually (Metric.ball_mem_nhds τ hr),
    (continuous_snd.tendsto (τ, τ)).eventually (Metric.ball_mem_nhds τ hr)]
    with ⟨t₀, t₁⟩ (d₀ : dist t₀ τ < r) (d₁ : dist t₁ τ < r) h₀ h₁ hbefore hafter
  simp only at h₀ h₁ hbefore hafter ⊢
  rw [Real.dist_eq, abs_lt] at d₀ d₁
  have ok : ∀ t ∈ Icc t₀ t₁, dist t τ < r := fun t ht => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have m₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 (h₀.trans h₁).le
  have m₁ : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.2 (h₀.trans h₁).le
  have mτ : τ ∈ Icc t₀ t₁ := ⟨h₀.le, h₁.le⟩
  obtain ⟨⟨T₀, -⟩, -⟩ := good (ok _ m₀)
  obtain ⟨⟨T₁, -⟩, -⟩ := good (ok _ m₁)
  have a₀ := hbefore t₀ ⟨le_rfl, h₀⟩
  have a₁ := hafter t₁ ⟨h₁, le_rfl⟩
  obtain ⟨δ₁, S₁⟩ := (hL t₀).exists_isSlabSize (T₀.isSlab_fst a₀)
  obtain ⟨δ₂, S₂⟩ := (hL t₀).exists_isSlabSize (T₀.isSlab_snd a₀)
  obtain ⟨δ₃, S₃⟩ := (hL t₁).exists_isSlabSize (T₁.symm.isSlab_fst a₁)
  obtain ⟨δ₄, S₄⟩ := (hL t₁).exists_isSlabSize (T₁.symm.isSlab_snd a₁)
  set δ := ([δ₁, δ₂, δ₃, δ₄, ((L t₀).height b - (L t₀).height a) / 2,
    ((L t₁).height a - (L t₁).height b) / 2].foldr min (w / 2)) with hδ
  simp only [List.foldr_cons, List.foldr_nil] at hδ
  have δpos : 0 < δ := by
    have := S₁.1; have := S₂.1; have := S₃.1; have := S₄.1
    simp only [hδ, lt_min_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have δle : δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧
      δ ≤ ((L t₀).height b - (L t₀).height a) / 2 ∧
      δ ≤ ((L t₁).height a - (L t₁).height b) / 2 ∧ δ ≤ w / 2 := by
    have h := le_refl δ
    conv_rhs at h => rw [hδ]
    simpa only [le_min_iff] using h
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇⟩ := δle
  -- the cuts before and after the meeting
  have cut : ∀ t ∈ Icc t₀ t₁, ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) →
      (L t).height x ≤ (L t).height y →
      (L t).IsWindowCut x y (h - w) (h + w) δ := fun t ht x y hxy hle => by
    obtain ⟨⟨T, -⟩, na, nb⟩ := good (ok t ht)
    rw [abs_lt] at na nb
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨T, δpos, hle, by linarith, by linarith⟩
    · exact ⟨T.symm, δpos, hle, by linarith, by linarith⟩
  have pass : ∀ t ∈ Icc t₀ t₁, (L t).IsPassing
      (Subtype.val : (L τ).Crossing h → Fin S.numSegments) (h - w) (h + w) :=
    fun t ht => (good (ok t ht)).1.2
  let f : (L τ).Crossing h → Fin S.numSegments := Subtype.val
  have inG : ∀ {x y}, x ≤ y → t₀ ≤ x → y ≤ t₁ → ∀ s, ∃ t ∈ Icc t₀ t₁,
      Layout.between L x y s = L t ∧ x ≤ t ∧ t ≤ y := fun {x y} hxy hx hy s => by
    obtain ⟨t, ht, e⟩ := between_eq L hxy s
    exact ⟨t, ⟨hx.trans ht.1, ht.2.trans hy⟩, e, ht.1, ht.2⟩
  have heτ : (L τ).height a = (L τ).height b := hm.height_eq
  have k₁ := (hF.between (t₀ := t₀) (t₁ := τ)).wordIsotopic_windowWord (fun _ => hL _)
    (a := a) (b := b) (p := h - w) (q := h + w) (δ := δ) (f := f)
    (fun s => by
      obtain ⟨t, ht, e, -, hle⟩ := inG h₀.le le_rfl h₁.le s
      rw [e]
      refine cut t ht a b (.inl ⟨rfl, rfl⟩) ?_
      rcases hle.eq_or_lt with rfl | hlt
      exacts [heτ.le, (hbefore t ⟨ht.1, hlt⟩).le])
    (fun s => by obtain ⟨t, ht, e, -⟩ := inG h₀.le le_rfl h₁.le s; rw [e]; exact pass t ht)
  have k₂ := (hF.between (t₀ := τ) (t₁ := t₁)).wordIsotopic_windowWord (fun _ => hL _)
    (a := b) (b := a) (p := h - w) (q := h + w) (δ := δ) (f := f)
    (fun s => by
      obtain ⟨t, ht, e, hle, -⟩ := inG h₁.le h₀.le le_rfl s
      rw [e]
      refine cut t ht b a (.inr ⟨rfl, rfl⟩) ?_
      rcases hle.eq_or_lt with rfl | hlt
      exacts [heτ.ge, (hafter t ⟨hlt, ht.2⟩).le])
    (fun s => by obtain ⟨t, ht, e, -⟩ := inG h₁.le h₀.le le_rfl s; rw [e]; exact pass t ht)
  simp only [between_zero, between_one] at k₁ k₂
  have c₀ := cut t₀ m₀ a b (.inl ⟨rfl, rfl⟩) a₀.le
  have c₁ := cut t₁ m₁ b a (.inr ⟨rfl, rfl⟩) a₁.le
  have P₀ := c₀.wordIsotopic_pairWord (hL t₀) (pass t₀ m₀) a₀ (by linarith)
    ⟨δpos, fun d hd => S₁.2 d ⟨hd.1, hd.2.trans l₁⟩⟩ ⟨δpos, fun d hd => S₂.2 d ⟨hd.1,
        hd.2.trans l₂⟩⟩
  have P₁ := c₁.wordIsotopic_pairWord (hL t₁) (pass t₁ m₁) a₁ (by linarith)
    ⟨δpos, fun d hd => S₃.2 d ⟨hd.1, hd.2.trans l₃⟩⟩ ⟨δpos, fun d hd => S₄.2 d ⟨hd.1,
        hd.2.trans l₄⟩⟩
  have sw := (cut τ mτ a b (.inl ⟨rfl, rfl⟩) heτ.le).wordIsotopic_windowWord_swap (hL τ)
    (pass τ mτ) heτ
  have free : ∀ {s}, (s = h - w ∨ s = h + w) → ∀ t ∈ Icc t₀ t₁, ∀ c, (L t).height c ≠ s :=
    fun hs t ht c => by
      have T := good (ok t ht)
      obtain ⟨⟨T, -⟩, na, nb⟩ := T
      rw [abs_lt] at na nb
      intro e
      rcases T.eq_or c (by rw [e, ← hh]; rcases hs with rfl | rfl <;> constructor <;> linarith)
        with rfl | rfl <;> rcases hs with rfl | rfl <;> linarith
  have ep := hF.wordIsotopic_edgeWord_between hL h₀.le h₁.le T₀.neg_one_le
    (T₀.lt.trans T₀.lt_one) (free (.inl rfl))
  have eq := hF.wordIsotopic_edgeWord_between hL h₀.le h₁.le
    (T₀.neg_one_le.trans T₀.lt.le) T₀.lt_one (free (.inr rfl))
  have hfreeG : ∀ {x y}, x ≤ y → t₀ ≤ x → y ≤ t₁ → ∀ {s}, (s = h - w ∨ s = h + w) →
      ∀ u c, (Layout.between L x y u).height c ≠ s := fun hxy hx hy _ hs u c => by
    obtain ⟨t, ht, e, -⟩ := inG hxy hx hy u
    rw [e]
    exact free hs t ht c
  have path : ∀ {x y}, x ≤ y → t₀ ≤ x → y ≤ t₁ → ∀ {s}, (s = h - w ∨ s = h + w) →
      IsPath ((L x).endsAt s) (edgeWord (Layout.between L x y) fun _ => s) ((L y).endsAt s) :=
    fun {x y} hxy hx hy {s} hs => by
      have hs' : -1 ≤ s ∧ s < 1 := by
        rcases hs with rfl | rfl <;>
          constructor <;> linarith [T₀.neg_one_le, T₀.lt, T₀.lt_one]
      have := (hF.between (t₀ := x) (t₁ := y)).isPath_edgeWord (fun _ => hL _) (p := fun _ => s)
        continuous_const (fun k u => (hF.between (t₀ := x) (t₁ := y)).across_iff_of_free hs'.1 hs'.2
          (fun u c hc => hfreeG hxy hx hy hs u c (le_antisymm hc.2 hc.1))
              (left_mem_Icc.2 le_rfl) k u)
        (hfreeG hxy hx hy hs)
      simpa using this
  have q₁ := path h₁.le h₀.le le_rfl (.inr rfl : h + w = h - w ∨ _)
  have p₁ := path h₀.le le_rfl h₁.le (.inl rfl : h - w = h - w ∨ _)
  have s₁ := (eq.symm.appendLeft P₀.isPath_right).trans
    ((P₀.symm.appendRight eq.isPath_left).trans
      (by simpa only [List.append_assoc] using k₁.appendRight q₁))
  have s₂ := ((sw.appendRight q₁).trans k₂).appendLeft p₁
  have s₃ := ep.append P₁
  simp only [List.append_assoc] at s₁ s₂ s₃
  exact s₁.trans (s₂.trans s₃)

end Layout

end Canon.Skein.RibbonLevel

end
