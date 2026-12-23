import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSliceSlab
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WordFamily

/-!
# The word of a layout read on a chart of slices

A layout whose segments follow the strands of a chart of a word of slices, framed to the left and
with no strand over or under a passed vertex, has that word up to isotopy.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.wordIsotopic_word`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Chart

variable {C : Chart κ} {n : ℕ} {point : Fin n → Point} {label : Fin n → CouponLabel κ Coupon}

/-- An empty word is shown on every smaller interval. -/
theorem IsWord.mono {s : List (TangleEnd κ)} {a b p q : ℝ} (hp : a ≤ p) (hq : q ≤ b)
    (h : C.IsWord point label [] s a b) : C.IsWord point label [] s p q := by
  obtain ⟨hnc, l, hls, hl, hsp, ho⟩ := h
  exact ⟨fun k hk => hnc k ⟨hp.trans hk.1, hk.2.trans hq⟩, l, hls,
    ⟨hl.1, fun i h₁ h₂ => hl.2 i (h₁.trans hq) (hp.trans h₂)⟩,
    fun i hi => ⟨(hsp i hi).1.trans hp, hq.trans (hsp i hi).2⟩,
    fun t ht => ho t ⟨hp.trans ht.1, ht.2.trans hq⟩⟩

end Chart

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}
  (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes) (hD : L.IsFramedLeft)
  (hreg : L.IsRegular) (hlt : ∀ i, C.lo i < C.hi i) (hG : C.IsGraphs)
  (hgp : ∀ a x, (L.eventAt a).event = .pass x → C.IsApart (L.height a))
include hR hL hs hD

omit hR hL hs hD in
/-- Between two starts of one list the segments go on. -/
theorem IsStart.reaches_across {p q : ℝ} {l : List S.EventNode} (h : L.IsStart p l)
    (h' : L.IsStart q l) (k : L.Across p) {s : ℝ} (hm : s ∈ Icc p q) (hd : L.dir k.1 1 ≠ 0) :
    L.Reaches k.1 s := by
  refine (L.reaches_iff hd).2 ⟨k.2.1.trans hm.1, hm.2.trans ?_⟩
  obtain ⟨b, hb⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (L.highNode k.1)
  · have := k.2.2
    rw [← hb, ← L.height_eq] at this ⊢
    by_cases hbl : b ∈ l
    · exact (h'.lt_height b hbl).le
    · exact absurd this (h.height_lt b hbl).not_gt
  · have := k.2.2
    rw [hi] at this ⊢
    rcases i with i | i <;> simp [pos] at this ⊢
    · linarith [h.neg_one_le]
    · exact h'.lt_one.le

variable {l : List (Fin C.size)}

/-- Moving the start along strands that go on gives the word of their standard path. -/
theorem IsRead.wordIsotopic_move (hG : C.IsGraphs) {p q : ℝ} {es : List S.EventNode}
    (h : L.IsStart p es) (h' : L.IsStart q es) (hpq : p ≤ q) (hn : l.Nodup)
    (hspan : C.IsSpanning p q l) (hl : ∀ i, i ∈ l ↔ C.lo i ≤ p ∧ p < C.hi i) :
    WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p es)
      (levelWord (C.endOn l) (C.levelOn l) p q ++ L.wordFrom q es) := by
  have free : ∀ s ∈ Icc p q, ∀ a, L.height a ≠ s := fun s hs' a => by
    by_cases ha : a ∈ es
    · exact (hs'.2.trans_lt (h'.lt_height a ha)).ne'
    · exact ((h.height_lt a ha).trans_le hs'.1).ne
  have hF : C.Follows (fun k : L.Across p => strand k.1) (L.acrossEnd p)
      (fun s k => L.levelPoint k.1 s s) p q l :=
    hR.follows hL hD Subtype.val_injective hpq
      (fun s hs' k => h.reaches_across h' k hs' (hs _)) free (fun _ => rfl)
      (fun _ _ _ => rfl)
      (fun x => ⟨fun hx => hR.exists_across hL hs ⟨h.neg_one_le, h.lt_one⟩ ((hl x).1 hx),
        fun ⟨k, hk⟩ => (hl x).2 (hk ▸ ⟨(hR.lo_le k.1).trans k.2.1,
          k.2.2.trans_le (hR.le_hi k.1)⟩)⟩) hn
  have key := hF.wordIsotopic_levelOn (Coupon := Coupon) hpq
    fun i hi => hG.continuousOn (hspan i hi).1 (hspan i hi).2
  have hm := h.wordIsotopic_wordFrom_move hL h' hpq
  refine hm.trans ?_
  have hrest := h'.isPath_wordFrom hL
  have hsplit : IsPath (Coupon := Coupon) (L.endsAt p) (levelWord (Coupon := Coupon) (L.acrossEnd p)
      (fun s (k : L.Across p) => L.levelPoint k.1 s s) p q) (L.endsAt q) := by
    obtain ⟨u, h₁, h₂⟩ := isPath_append_iff.1 hm.isPath_right
    rwa [h₂.src_ext hrest] at h₁
  exact (key.cast rfl (key.isPath_left.tgt_unique hsplit)).appendRight hrest

include hreg hlt hG hgp

omit hL hD hreg hG hgp in
/-- Between heights where no vertex or coupon is, strands that reach one end reach the other. -/
theorem IsRead.mem_iff_of_spanning {p q : ℝ} {es : List S.EventNode} (h : L.IsStart q es)
    (hp : -1 ≤ p) (hpq : p < q) (hspan : C.IsSpanning p q l)
    (hlist : ∀ i, C.lo i ≤ q → p ≤ C.hi i → i ∈ l) :
    (∀ i, i ∈ l ↔ C.lo i ≤ p ∧ p < C.hi i) ∧ ∀ i, i ∈ l ↔ C.lo i ≤ q ∧ q < C.hi i :=
  ⟨fun i => ⟨fun hi => ⟨(hspan i hi).1, hpq.trans_le (hspan i hi).2⟩,
      fun hi => hlist i (hi.1.trans hpq.le) hi.2.le⟩,
    fun i => ⟨fun hi => ⟨(hspan i hi).1.trans hpq.le, hR.lt_hi_of_free hs hlt
        ⟨hp.trans_lt hpq, h.lt_one⟩ h.height_ne (hspan i hi).2⟩,
      fun hi => hlist i hi.1 (hpq.le.trans hi.2.le)⟩⟩

/-- Across strands that go on, every vertex being passed, the word is that of their standard
path. -/
theorem IsRead.wordIsotopic_steady : ∀ (es : List S.EventNode) {p q : ℝ}, L.IsStart p es →
    p < q → q < 1 → (∀ a, L.height a ≠ q) →
    ∀ {l : List (Fin C.size)}, l.Nodup → C.IsSpanning p q l →
    (∀ i, C.lo i ≤ q → p ≤ C.hi i → i ∈ l) → (∀ s ∈ Icc p q, IsLevel (C.levelOn l s)) →
    (∀ a, L.height a ∈ Ioo p q → ∃ x, (L.eventAt a).event = .pass x) →
    ∃ es', L.IsStart q es' ∧ WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p es)
      (levelWord (C.endOn l) (C.levelOn l) p q ++ L.wordFrom q es') := by
  intro es
  induction es with
  | nil =>
    intro p q h hpq hq free l hn hspan hlist hlev _
    have h' : L.IsStart q [] := ⟨h.neg_one_le.trans hpq.le, hq, List.Pairwise.nil, by simp,
      fun a _ => (h.height_lt a List.not_mem_nil).trans hpq⟩
    exact ⟨[], h', hR.wordIsotopic_move hL hs hD hG h h' hpq.le hn hspan
      (hR.mem_iff_of_spanning hs hlt h' h.neg_one_le hpq hspan hlist).1⟩
  | cons a rest ih =>
    intro p q h hpq hq free l hn hspan hlist hlev hpass
    rcases (free a).lt_or_gt with haq | haq
    · have hmid := h.lt_midCut hL
      set c := min (L.midCut a rest) ((L.height a + q) / 2) with hcdef
      have hac : L.height a < c := lt_min hmid (by linarith)
      have hcq : c < q := (min_le_right _ _).trans_lt (by linarith)
      have ht := h.tail hL
      have hpa : p < L.height a := h.lt_height a List.mem_cons_self
      have hc : L.IsStart c rest := by
        refine ⟨h.neg_one_le.trans (hpa.trans hac).le, hcq.trans hq, ht.sorted,
          fun b hb => (min_le_left _ _).trans_lt (ht.lt_height b hb), fun b hb => ?_⟩
        by_cases e : b = a
        · exact e ▸ hac
        · exact (h.height_lt b (by simp [e, hb])).trans (hpa.trans hac)
      have hS := h.isSlab hc hac
      obtain ⟨x, hx⟩ := hpass a ⟨hpa, haq⟩
      have hspan₁ : C.IsSpanning p c l := fun i hi =>
        ⟨(hspan i hi).1, hcq.le.trans (hspan i hi).2⟩
      have hslab := hR.wordIsotopic_slabWord_passed hL hs hD hreg hlt hG hS hc.lt_one hx
        (hgp a x hx) hn hspan₁ (fun i h₁ h₂ => hlist i (h₁.trans hcq.le) h₂)
        fun s hs' => hlev s ⟨hs'.1, hs'.2.trans hcq.le⟩
      have hpc : p < c := hpa.trans hac
      obtain ⟨es', hes', hw⟩ := ih hc hcq hq free hn
        (fun i hi => ⟨(hspan i hi).1.trans hpc.le, (hspan i hi).2⟩)
        (fun i h₁ h₂ => hlist i h₁ (hpc.le.trans h₂))
        (fun s hs' => hlev s ⟨hpc.le.trans hs'.1, hs'.2⟩)
        fun b hb => hpass b ⟨hpc.trans hb.1, hb.2⟩
      refine ⟨es', hes', (h.wordIsotopic_wordFrom_cons hL hc hac).trans
        ((hslab.append hw).trans ?_)⟩
      obtain ⟨hmp, hmq⟩ :=
        hR.mem_iff_of_spanning hs hlt hes' h.neg_one_le hpq hspan hlist
      have ep := (hR.endsAt_eq hL hs hD ⟨h.neg_one_le, h.lt_one⟩ h.height_ne hn hmp).1
      have eq' := (hR.endsAt_eq hL hs hD ⟨hes'.neg_one_le, hq⟩ free hn hmq).1
      have hγ := C.continuousOn_levelOn (l := l) fun i hi =>
        hG.continuousOn (hspan i hi).1 (hspan i hi).2
      have hj := wordIsotopic_levelWord_append (Coupon := Coupon) (e := C.endOn l) hpc.le hcq.le
        hγ hlev
      rw [← ep, ← eq'] at hj
      rw [← List.append_assoc]
      exact hj.appendRight (hes'.isPath_wordFrom hL)
    · have hall : ∀ b ∈ a :: rest, q < L.height b := by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [haq, haq.trans ((List.pairwise_cons.1 h.sorted).1 b hb)]
      have h' : L.IsStart q (a :: rest) := ⟨h.neg_one_le.trans hpq.le, hq, h.sorted, hall,
        fun b hb => (h.height_lt b hb).trans hpq⟩
      exact ⟨_, h', hR.wordIsotopic_move hL hs hD hG h h' hpq.le hn hspan
        (hR.mem_iff_of_spanning hs hlt h' h.neg_one_le hpq hspan hlist).1⟩

/-- Where the chart shows no slice the word does not change. -/
theorem IsRead.wordIsotopic_stay {s : List (TangleEnd κ)} {p q : ℝ} {es : List S.EventNode}
    (h : L.IsStart p es) (hpq : p < q) (hq : q < 1) (free : ∀ b, L.height b ≠ q)
    (hw : C.IsWord L.coupon S.label [] s p q) :
    ∃ es', L.IsStart q es' ∧ L.endsAt p = s ∧ L.endsAt q = s ∧
      WordIsotopic s (levelEnds S.top L.top) (L.wordFrom p es) (L.wordFrom q es') := by
  obtain ⟨hnc, l, rfl, hl, hsp, ho⟩ := hw
  obtain ⟨es', hes', key⟩ := hR.wordIsotopic_steady hL hs hD hreg hlt hG hgp es h hpq hq free
    hl.1 hsp hl.2 (fun t ht => (ho t ht).isLevel_levelOn) fun b hb =>
      hR.exists_pass hL hs hreg
        (fun i hi => (hsp i (hl.2 i (hi.trans_le hb.2.le)
          (hb.1.le.trans (hi.ge.trans (hlt i).le)))).1.not_gt (hb.1.trans_eq hi.symm))
        (fun i hi => (hsp i (hl.2 i (((hlt i).le.trans hi.le).trans hb.2.le)
          (hb.1.le.trans hi.ge))).2.not_gt (hi.trans_lt hb.2))
        fun c hc => hnc c (by subst hc; exact ⟨hb.1.le, hb.2.le⟩)
  obtain ⟨hmp, hmq⟩ := hR.mem_iff_of_spanning hs hlt hes' h.neg_one_le hpq hsp hl.2
  have ep := (hR.endsAt_eq hL hs hD ⟨h.neg_one_le, h.lt_one⟩ h.height_ne hl.1 hmp).2
    (ho p (left_mem_Icc.2 hpq.le))
  have eq' := (hR.endsAt_eq hL hs hD ⟨hes'.neg_one_le, hq⟩ free hl.1 hmq).2
    (ho q (right_mem_Icc.2 hpq.le))
  refine ⟨es', hes', ep, eq', ?_⟩
  rw [ep] at key
  exact key.trans ((Chart.wordIsotopic_levelOn_nil hpq.le
    (fun i hi => hG.continuousOn (hsp i hi).1 (hsp i hi).2) ho).appendRight
      (eq' ▸ hes'.isPath_wordFrom hL))

/-- A slice of the chart is the word between its two heights. -/
theorem IsRead.wordIsotopic_slice {x : Slice κ Coupon} {p q : ℝ} {es : List S.EventNode}
    (h : L.IsStart p es) (hpq : p < q) (hq : q < 1) (free : ∀ b, L.height b ≠ q)
    (hx : C.IsSlice L.coupon S.label x p q) :
    ∃ es', L.IsStart q es' ∧ IsPath (L.endsAt p) [x] (L.endsAt q) ∧
      WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p es)
        ([x] ++ L.wordFrom q es') := by
  rcases hx.crossing_or_event (fun i => (hlt i).le) with
    ⟨⟨u, v, o, hgen⟩, hends, hno⟩ | ⟨m, hm, -, -, hev, hsl, hsrc, htgt⟩
  · obtain ⟨x₁, g, x₂⟩ := x
    obtain ⟨A, B, hA, hB, hsp, -, hg⟩ := hx
    dsimp only at hgen hA hB
    subst hgen hA hB
    obtain ⟨i, j, rfl, rfl, hij, hl, -, hord, hp, hq', hz⟩ := hg
    have hspan : C.IsSpanning p q (A ++ i :: j :: B) := fun k hk => by
      simp only [List.mem_append, List.mem_cons] at hk
      rcases hk with hk | rfl | rfl | hk
      exacts [hsp k (List.mem_append_left _ hk), hij k (by simp), hij k (by simp),
        hsp k (List.mem_append_right _ hk)]
    have hlev : ∀ t ∈ Icc p q, IsLevel (C.levelOn (A ++ i :: j :: B) t) := fun t ht => by
      refine ⟨fun k k' e => Subtype.ext ?_, fun _ => drawnFrame_ne_zero _⟩
      have e₀ : C.place k.1 t 0 = C.place k'.1 t 0 := congrArg Prod.fst e
      have e₂ : C.place k.1 t 2 = C.place k'.1 t 2 := congrArg Prod.snd e
      have inj : ∀ {r}, C.IsOrdered t r → k.1 ∈ r → k'.1 ∈ r → k.1 = k'.1 := fun ho hk hk' =>
        List.inj_on_of_nodup_map (f := fun y => C.place y t 0)
          (List.pairwise_map.2 (ho.imp ne_of_lt)) hk hk' e₀
      have h₁ := k.2
      have h₂ := k'.2
      simp only [List.mem_append, List.mem_cons] at h₁ h₂
      by_contra hne
      have hi : ¬(k.1 ∈ A ++ i :: B ∧ k'.1 ∈ A ++ i :: B) := fun hh =>
        hne (inj (hord t ht).1 hh.1 hh.2)
      have hj : ¬(k.1 ∈ A ++ j :: B ∧ k'.1 ∈ A ++ j :: B) := fun hh =>
        hne (inj (hord t ht).2 hh.1 hh.2)
      simp only [List.mem_append, List.mem_cons] at hi hj
      have : k.1 = i ∧ k'.1 = j ∨ k.1 = j ∧ k'.1 = i := by tauto
      rcases this with ⟨ek, ek'⟩ | ⟨ek, ek'⟩ <;> rw [ek, ek'] at e₀ e₂
      · have := hz t ht e₀; cases o <;> simp [e₂] at this
      · have := hz t ht e₀.symm; cases o <;> simp [e₂] at this
    obtain ⟨es', hes', key⟩ := hR.wordIsotopic_steady hL hs hD hreg hlt hG hgp es h hpq hq free
      hl.1 hspan hl.2 hlev fun b hb =>
        hR.exists_pass hL hs hreg (fun k hk => (hends k).1 (hk ▸ hb))
          (fun k hk => (hends k).2 (hk ▸ hb)) fun c hc => hno c (by subst hc; exact hb)
    obtain ⟨hmp, hmq⟩ := hR.mem_iff_of_spanning hs hlt hes' h.neg_one_le hpq hspan hl.2
    have hperm : (A ++ j :: i :: B).Perm (A ++ i :: j :: B) :=
      (List.Perm.swap i j B).append_left A
    have hpI := left_mem_Icc.2 hpq.le
    have hqI := right_mem_Icc.2 hpq.le
    have ep := (hR.endsAt_eq hL hs hD ⟨h.neg_one_le, h.lt_one⟩ h.height_ne hl.1 hmp).2
      ((hord p hpI).1.insert_pair (hord p hpI).2 hp)
    have eq' := (hR.endsAt_eq hL hs hD ⟨hes'.neg_one_le, hq⟩ free (hperm.nodup_iff.2 hl.1)
      fun k => hperm.mem_iff.trans (hmq k)).2 ((hord q hqI).2.insert_pair (hord q hqI).1 hq')
    have hc : ∀ k ∈ A ++ i :: j :: B, ContinuousOn (C.place k) (Icc p q) := fun k hk =>
      hG.continuousOn (hspan k hk).1 (hspan k hk).2
    have hcross := ((Chart.follows_levelOn (List.Perm.refl _) hl.1 hc hlev).wordIsotopic_crossing
      (Coupon := Coupon) hpq.le rfl hc hord hz hp).2 hq'
    rw [← ep, ← eq'] at hcross
    exact ⟨es', hes', hcross.isPath_right,
      key.trans (hcross.appendRight (hes'.isPath_wordFrom hL))⟩
  · have hm1 : m ∈ Ioo (-1 : ℝ) 1 := ⟨h.neg_one_le.trans_lt hm.1, hm.2.trans hq⟩
    obtain ⟨a, ha⟩ : ∃ a, L.height a = m := by
      rcases hev with ⟨i, hi⟩ | ⟨c, hc⟩
      · obtain ⟨a, ha, -⟩ := hR.exists_node_at_end hs (hlt i) (hi.imp Eq.symm Eq.symm) hm1
        exact ⟨a, ha⟩
      · exact ⟨.inr c, hc⟩
    subst ha
    obtain ⟨ε, hε, hεp, hεq, hεa⟩ : ∃ ε > 0, ε < L.height a - p ∧ ε < q - L.height a ∧
        ∀ b, b ≠ a → ε < |L.height b - L.height a| := by
      have key : ∀ r : ℝ, 0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r := fun r hr =>
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)
      obtain ⟨ε, ⟨⟨h₁, h₂⟩, h₃⟩, h₀⟩ := ((((key _ (sub_pos.2 hm.1)).and
        (key _ (sub_pos.2 hm.2))).and (eventually_all.2 fun b : S.EventNode =>
          eventually_imp_distrib_left.2 fun hb : b ≠ a =>
            key _ (abs_pos.2 (sub_ne_zero.2 fun e => hb (hreg e))))).and
          self_mem_nhdsWithin).exists
      exact ⟨ε, h₀, h₁, h₂, h₃⟩
    set p' := L.height a - ε
    set q' := L.height a + ε
    have only : ∀ b, L.height b ∈ Icc p' q' → b = a := fun b hb => by
      by_contra hne
      exact (hεa b hne).not_ge (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    have free' : ∀ {r}, r = p' ∨ r = q' → ∀ b, L.height b ≠ r := fun {r} hr b e => by
      have := only b (by rcases hr with rfl | rfl <;> constructor <;> linarith)
      subst this
      rcases hr with rfl | rfl <;> linarith
    obtain ⟨es₁, h₁, ep, ep', k₁⟩ := hR.wordIsotopic_stay hL hs hD hreg hlt hG hgp h
      (q := p') (by linarith) (by linarith [hm1.2]) (free' (.inl rfl))
      (hsrc p' ⟨by linarith, by linarith⟩)
    obtain ⟨rest, rfl⟩ : ∃ rest, es₁ = a :: rest := by
      have ha : a ∈ es₁ := by_contra fun hn => by linarith [h₁.height_lt a hn]
      obtain _ | ⟨b, rest⟩ := es₁
      · simp at ha
      · refine ⟨rest, ?_⟩
        rcases List.mem_cons.1 ha with rfl | ha'
        · rfl
        · have := (List.pairwise_cons.1 h₁.sorted).1 a ha'
          obtain rfl := only b ⟨(h₁.lt_height b List.mem_cons_self).le, by linarith⟩
          exact absurd this (lt_irrefl _)
    obtain ⟨hfst, hsorted⟩ := List.pairwise_cons.1 h₁.sorted
    have h₂ : L.IsStart q' rest := by
      refine ⟨by linarith [hm1.1], by linarith, hsorted, fun b hb => lt_of_not_ge fun hle => ?_,
        fun b hb => ?_⟩
      · obtain rfl := only b ⟨by linarith [hfst b hb], hle⟩
        exact (hfst b hb).false
      · by_cases e : b = a
        · rw [e]; linarith
        · linarith [h₁.height_lt b (by simp [e, hb])]
    have haq' : L.height a < q' := by linarith
    have hS := h₁.isSlab h₂ haq'
    have hslab : WordIsotopic (L.endsAt p') (L.endsAt q') (L.slabWord p' q' a) [x] := by
      obtain ⟨x₁, g, x₂⟩ := x
      obtain ⟨A, B, hA, hB, hsp, hord, hg⟩ := hsl p' ⟨by linarith, by linarith⟩ q'
        ⟨haq', by linarith⟩
      dsimp only at hA hB
      subst hA hB
      cases g with
      | crossing u v o =>
        obtain ⟨i, j, -, -, hij, hl, hnc, -⟩ := hg
        rcases hev with ⟨k, hk⟩ | ⟨c, hc⟩
        · have hkl := hl.2 k
            (hk.elim (fun e => e.trans_le haq'.le)
              fun e => ((hlt k).le.trans e.le).trans haq'.le)
            (hk.elim (fun e => (show p' ≤ L.height a by linarith).trans (e.ge.trans (hlt k).le))
              fun e => (show p' ≤ L.height a by linarith).trans e.ge)
          have hks : C.lo k ≤ p' ∧ q' ≤ C.hi k := by
            simp only [List.mem_append, List.mem_cons] at hkl
            rcases hkl with hkl | rfl | rfl | hkl
            exacts [hsp k (List.mem_append_left _ hkl), hij k (by simp), hij k (by simp),
              hsp k (List.mem_append_right _ hkl)]
          rcases hk with hk | hk <;> linarith [hks.1, hks.2]
        · exact absurd ⟨by linarith, by linarith⟩ (hnc c)
      | cup u =>
        exact hR.wordIsotopic_slabWord_cup hL hs hD hreg hlt hG hgp hS h₂.lt_one hsp hord hg
      | cap u =>
        exact hR.wordIsotopic_slabWord_cap hL hs hD hreg hlt hG hgp hS h₂.lt_one hsp hord hg
      | coupon box =>
        exact hR.wordIsotopic_slabWord_coupon hL hs hD hreg hlt hG hS h₂.lt_one hsp hord hg
    obtain ⟨es', h₃, eq', eq, k₃⟩ := hR.wordIsotopic_stay hL hs hD hreg hlt hG hgp h₂
      (q := q) (by linarith) hq free (htgt q' ⟨by linarith, by linarith⟩)
    have hp' := hslab.isPath_right
    rw [ep', eq'] at hp'
    refine ⟨es', h₃, by rw [ep, eq]; exact hp', ?_⟩
    rw [ep]
    have k₂ := (h₁.wordIsotopic_wordFrom_cons hL h₂ haq').trans
      (hslab.appendRight (h₂.isPath_wordFrom hL))
    rw [ep'] at k₂
    exact (k₁.trans k₂).trans (k₃.appendLeft hp')

omit hreg hlt hgp in
/-- Above all vertices and coupons there is no word if the strands keep their order. -/
theorem IsRead.wordIsotopic_top {p : ℝ} (h : L.IsStart p []) {l : List (Fin C.size)}
    (hn : l.Nodup) (hl : ∀ i, i ∈ l ↔ C.lo i ≤ p ∧ p < C.hi i) (hspan : C.IsSpanning p 1 l)
    (ho : ∀ t ∈ Icc p 1, C.IsOrdered t l) :
    WordIsotopic (l.map C.strandEnd) (levelEnds S.top L.top) (L.wordFrom p []) [] := by
  have free : ∀ t ∈ Icc p 1, ∀ b, L.height b ≠ t := fun t ht b =>
    ((h.height_lt b List.not_mem_nil).trans_le ht.1).ne
  have hreach : ∀ t ∈ Icc p 1, ∀ k : L.Across p, L.Reaches k.1 t := fun t ht k => by
    obtain ⟨j, hj⟩ := h.exists_top k
    exact (L.reaches_iff (dir_ne_zero_across k)).2
      ⟨k.2.1.trans ht.1, by rw [hj]; simpa [pos] using ht.2⟩
  have hF : C.Follows (fun k : L.Across p => strand k.1) (L.acrossEnd p)
      (fun s k => L.levelPoint k.1 s s) p 1 l :=
    hR.follows hL hD Subtype.val_injective h.lt_one.le hreach free (fun _ => rfl)
      (fun _ _ _ => rfl)
      (fun x => ⟨fun hx => hR.exists_across hL hs ⟨h.neg_one_le, h.lt_one⟩ ((hl x).1 hx),
        fun ⟨k, hk⟩ => (hl x).2 (hk ▸ ⟨(hR.lo_le k.1).trans k.2.1,
          k.2.2.trans_le (hR.le_hi k.1)⟩)⟩) hn
  have hc : Continuous fun t (k : L.Across p) => L.levelPoint k.1 t t :=
    continuous_pi fun k => (isFamily_const L).continuous_levelPoint
      (fun _ => dir_ne_zero_across k) (continuous_const (y := (0 : ℝ))) continuous_id continuous_id
  have k₀ := wordIsotopic_levelWord_comp (Coupon := Coupon) (e := L.acrossEnd p)
    (φ := fun u : ℝ => p + u * (1 - p)) zero_le_one (by fun_prop)
    (fun x _ y _ hxy => by simp only; nlinarith [h.lt_one]) hc.continuousOn
    fun t ht => h.isLevel_above hL (by simpa using ht)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at k₀
  have k₁ := hF.wordIsotopic_levelOn (Coupon := Coupon) h.lt_one.le fun i hi =>
    hG.continuousOn (hspan i hi).1 (hspan i hi).2
  rw [(h.levelEnds_top hL).2] at k₀ k₁
  rw [hF.levelEnds_eq (left_mem_Icc.2 h.lt_one.le) (ho p (left_mem_Icc.2 h.lt_one.le))] at k₀ k₁
  have k₂ := Chart.wordIsotopic_levelOn_nil (Coupon := Coupon) h.lt_one.le
    (fun i hi => hG.continuousOn (hspan i hi).1 (hspan i hi).2) ho
  have k₃ := h.wordIsotopic_wordFrom_nil hL
  have e := (hR.endsAt_eq hL hs hD ⟨h.neg_one_le, h.lt_one⟩ h.height_ne hn hl).2
    (ho p (left_mem_Icc.2 h.lt_one.le))
  rw [e] at k₃
  exact (k₃.symm.trans k₀).trans (k₁.trans (k₂.cast rfl
    (k₂.isPath_left.tgt_unique k₁.isPath_right)))

/-- From a start just above a height, the word is the word shown from that height. -/
theorem IsRead.eventually_wordIsotopic : ∀ (w : List (Slice κ Coupon)) {s : List (TangleEnd κ)}
    {a : ℝ}, a ∈ Ico (-1 : ℝ) 1 → C.IsWord L.coupon S.label w s a 1 →
    ∀ᶠ p in 𝓝[≥] a, ∀ es, L.IsStart p es →
      WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p es) w := by
  intro w
  induction w with
  | nil =>
    intro s a ha hw
    filter_upwards [Ico_mem_nhdsGE ha.2] with p hp es hes
    obtain ⟨q, ⟨hpq, hall⟩, hq⟩ : ∃ q, (p < q ∧ ∀ b, L.height b < q) ∧ q < 1 :=
      (((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hp.2)).and
        (eventually_all.2 fun b => eventually_nhdsWithin_of_eventually_nhds
          (lt_mem_nhds (hL.height_mem b).2))).and
        (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ))).exists
    obtain ⟨es', hes', ep, eq', k⟩ := hR.wordIsotopic_stay hL hs hD hreg hlt hG hgp hes hpq hq
      (fun b => (hall b).ne) (hw.mono hp.1 hq.le)
    obtain rfl : es' = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb =>
      (hes'.lt_height b hb).not_gt (hall b)
    obtain ⟨-, l, hls, hl, hsp, ho⟩ := hw.mono (p := q) (q := 1) (hp.1.trans hpq.le) le_rfl
    have htop := hR.wordIsotopic_top hL hs hD hG hes' hl.1
      (fun i => ⟨fun hi => ⟨(hsp i hi).1, hq.trans_le (hsp i hi).2⟩,
        fun hi => hl.2 i (hi.1.trans hq.le) hi.2.le⟩) hsp ho
    rw [hls] at htop
    rw [ep]
    exact k.trans htop
  | cons x w ih =>
    intro s a ha hw
    obtain ⟨c, hc, hx, hw⟩ := hw
    have hc1 : c ∈ Ico (-1 : ℝ) 1 := ⟨ha.1.trans hc.1.le, hc.2⟩
    filter_upwards [hx.eventually_shift hG hc.1 (fun i => hw.lt_hi hc.2),
      Ico_mem_nhdsGE hc.1] with p hp hpc es hes
    obtain ⟨q, ⟨⟨hxq, hwq⟩, hfree⟩, hcq, hq⟩ :
        ∃ q, ((C.IsSlice L.coupon S.label x p q ∧
          ∀ es, L.IsStart q es → WordIsotopic (L.endsAt q) (levelEnds S.top L.top)
            (L.wordFrom q es) w) ∧ ∀ b, L.height b ≠ q) ∧ q ∈ Ioo c 1 :=
      ((((hp.and (ih hc1 hw)).filter_mono (nhdsWithin_mono c Ioi_subset_Ici_self)).and
        (eventually_all.2 fun b => show ∀ᶠ q in 𝓝[>] c, L.height b ≠ q by
          rcases le_or_gt (L.height b) c with hb | hb
          · filter_upwards [self_mem_nhdsWithin] with q hq using (hb.trans_lt hq).ne
          · filter_upwards [Ioo_mem_nhdsGT hb] with q hq using hq.2.ne')).and
        (Ioo_mem_nhdsGT hc.2)).exists
    obtain ⟨es', hes', hpx, k⟩ := hR.wordIsotopic_slice hL hs hD hreg hlt hG hgp hes
      (hpc.2.trans hcq) hq hfree hxq
    exact k.trans ((hwq es' hes').appendLeft hpx)

/-- A layout read on a chart of a word has that word. -/
theorem IsRead.wordIsotopic_word {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)}
    (hw : C.IsWord L.coupon S.label w s (-1) 1) :
    WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L.word w := by
  have h := (hR.eventually_wordIsotopic hL hs hD hreg hlt hG hgp w
    ⟨le_rfl, by norm_num⟩ hw).self_of_nhdsWithin (mem_Ici.2 le_rfl) _
      (hL.isStart_eventOrder hreg)
  rwa [hL.endsAt_neg_one] at h

end Layout

end Canon.Skein.RibbonLevel

end
