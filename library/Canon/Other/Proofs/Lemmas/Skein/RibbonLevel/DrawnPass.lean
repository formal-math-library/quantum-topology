import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnEventWord

/-!
# Passing vertices read on a chart

A vertex that a strand passes, no other strand being over or under it, leaves the word of the
standard path of the strands unchanged.

## Main definitions

* `Canon.Skein.RibbonLevel.Chart.IsApart`: the strands at a height differ in `x`.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.eventually_passWord`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Chart

variable {C : Chart κ}

variable (C) in
/-- The strands at the height differ in `x`. -/
def IsApart (y : ℝ) : Prop :=
  ∀ i j, y ∈ Icc (C.lo i) (C.hi i) → y ∈ Icc (C.lo j) (C.hi j) →
    C.place i y 0 = C.place j y 0 → i = j

/-- Strands that differ in `x` can be listed from left to right. -/
theorem exists_isOrdered {y : ℝ} {l : List (Fin C.size)} (hn : l.Nodup)
    (hx : ∀ i ∈ l, ∀ j ∈ l, C.place i y 0 = C.place j y 0 → i = j) :
    ∃ l', l.Perm l' ∧ C.IsOrdered y l' := by
  refine ⟨l.mergeSort fun i j => decide (C.place i y 0 ≤ C.place j y 0),
    (List.mergeSort_perm _ _).symm, ?_⟩
  have hs : (l.mergeSort fun i j => decide (C.place i y 0 ≤ C.place j y 0)).Pairwise
      fun i j => C.place i y 0 ≤ C.place j y 0 :=
    (List.pairwise_mergeSort (fun i j k h h' => by
      simp only [decide_eq_true_eq] at h h' ⊢; exact h.trans h')
      (fun i j => by simpa using le_total (C.place i y 0) (C.place j y 0)) l).imp (by simp)
  refine (List.Pairwise.and_mem.1 (hs.and ((List.mergeSort_perm _ _).nodup_iff.2 hn))).imp
    fun {i j} h => h.2.2.1.lt_of_ne fun e => h.2.2.2 ?_
  exact hx i ((List.mergeSort_perm _ _).mem_iff.1 h.1) j
    ((List.mergeSort_perm _ _).mem_iff.1 h.2.1) e

/-- An order from left to right holds for a while. -/
theorem eventually_isOrdered_near {h : ℝ} {l : List (Fin C.size)} (ho : C.IsOrdered h l)
    (hc : ∀ i ∈ l, ContinuousAt (C.place i) h) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (h - δ) (h + δ), C.IsOrdered s l := by
  have key : ∀ i j, [i, j].Sublist l → ∀ᶠ s in 𝓝 h, C.place i s 0 < C.place j s 0 :=
    fun i j hij => ((PiLp.continuous_apply 2 _ 0).continuousAt.comp
      (hc i (hij.subset (by simp)))).eventually_lt
      ((PiLp.continuous_apply 2 _ 0).continuousAt.comp (hc j (hij.subset (by simp))))
      (List.pairwise_iff_forall_sublist.1 ho hij)
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    eventually_all.2 fun j => eventually_imp_distrib_left.2 (key i j))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ s hs
  refine List.pairwise_iff_forall_sublist.2 fun {i j} hij => hall ?_ i j hij
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1, hδ.2], by linarith [hs.2, hδ.2]⟩

/-- The standard path of some strands follows them. -/
theorem follows_levelOn {l l' : List (Fin C.size)} (hl : l.Perm l') (hn : l.Nodup) {p q : ℝ}
    (hc : ∀ i ∈ l, ContinuousOn (C.place i) (Icc p q))
    (hlev : ∀ s ∈ Icc p q, IsLevel (C.levelOn l s)) :
    C.Follows Subtype.val (C.endOn l) (C.levelOn l) p q l' where
  injective := Subtype.val_injective
  range_eq x := ⟨fun hx => ⟨⟨x, hl.mem_iff.2 hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ hl.mem_iff.1 i.2⟩
  nodup := hl.nodup_iff.1 hn
  end_eq _ := rfl
  continuousOn := continuousOn_levelOn hc
  isLevel := hlev
  isLeft s _ := isLeft_levelOn l s
  place _ _ _ := rfl

end Chart

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

/-- A vertex passed by a strand, no other strand over or under it, gives no word. -/
theorem IsRead.eventually_passWord (hR : L.IsRead C strand) (hL : L.IsAdmissible)
    (hs : L.HasSlopes) (hD : L.IsFramedLeft) (hreg : L.IsRegular)
    (hlt : ∀ i, C.lo i < C.hi i) {a : S.EventNode} {x : TangleEnd κ}
    (hg : (L.eventAt a).event = .pass x) (hgp : C.IsApart (L.height a)) {p q : ℝ}
    (hS : L.IsSlab a p q) (hq : q < 1) {l : List (Fin C.size)} (hn : l.Nodup)
    (hspan : C.IsSpanning p q l) (hlist : ∀ i, C.lo i ≤ q → p ≤ C.hi i → i ∈ l)
    (hc : ∀ i ∈ l, ContinuousOn (C.place i) (Icc p q))
    (hlev : ∀ s ∈ Icc p q, IsLevel (C.levelOn l s)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ w,
      (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a)) w ∧
        WordIsotopic (Coupon := Coupon) (L.endsAt p) (L.endsAt q)
          (levelWord (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.belowPath a (L.eventAt a) δ) p (L.height a) ++ w ++
            levelWord (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.abovePath a (L.eventAt a) δ) (L.height a) q)
          (levelWord (C.endOn l) (C.levelOn l) p q) := by
  set h := L.height a
  have hsrc : (L.eventAt a).event.src.length = 1 := by rw [hg]; rfl
  have htgt : (L.eventAt a).event.tgt.length = 1 := by rw [hg]; rfl
  let j₀ : Fin (L.eventAt a).event.src.length := ⟨0, by omega⟩
  let j₁ : Fin (L.eventAt a).event.tgt.length := ⟨0, by omega⟩
  set i := strand ((L.eventAt a).below j₀)
  obtain ⟨hb₁, hb₂, hb₃⟩ := hR.leg_below hL hs j₀
  obtain ⟨ha₁, ha₂, ha₃⟩ := hR.leg_above hL hs j₁
  have hii : strand ((L.eventAt a).above j₁) = i :=
    hgp _ _ ⟨ha₁, ha₂.le⟩ ⟨hb₁.le, hb₂⟩ (by rw [ha₃, hb₃])
  have hmem : ∀ y, y ∈ l ↔ h ∈ Icc (C.lo y) (C.hi y) := fun y =>
    ⟨fun hy => ⟨(hspan y hy).1.trans hS.lt_height.le, hS.height_lt.le.trans (hspan y hy).2⟩,
      fun hy => hlist y (hy.1.trans hS.height_lt.le) (hS.lt_height.le.trans hy.2)⟩
  obtain ⟨l', hperm, ho⟩ := Chart.exists_isOrdered (C := C) (y := h) hn fun y hy z hz =>
    hgp y z ((hmem y).1 hy) ((hmem z).1 hz)
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (hperm.mem_iff.1 ((hmem i).2 ⟨hb₁.le, hb₂⟩))
  have ho' := ho
  simp only [Chart.IsOrdered, List.pairwise_append, List.pairwise_cons, List.mem_cons,
    forall_eq_or_imp] at ho'
  have hord : C.IsOrdered h (A ++ B) :=
    List.pairwise_append.2 ⟨ho'.1, ho'.2.1.2, fun y hy z hz => (ho'.2.2 y hy).2 z hz⟩
  have hcx : C.place i h 0 = L.pos (Shape.eventNode a) 0 := by rw [hb₃]
  have hAB : ∀ y, y ∈ A ++ B ↔ ∃ k : L.Crossing h, strand k.1 = y := fun y => by
    rw [hR.crossing_strand_iff hL hs hreg hlt]
    have e : y ∈ A ++ B ↔ y ∈ l ∧ y ≠ i := by
      have hnd := List.nodup_middle.1 (hperm.nodup_iff.1 hn)
      rw [hperm.mem_iff]
      simp only [List.nodup_cons] at hnd
      simp only [List.mem_append, List.mem_cons] at hnd ⊢
      constructor
      · exact fun hy => ⟨hy.imp_right .inr, fun e => hnd.1 (e ▸ hy)⟩
      · rintro ⟨hy | rfl | hy, hne⟩
        exacts [.inl hy, absurd rfl hne, .inr hy]
    rw [e, hmem]
    refine and_congr_right fun hy => ⟨fun hne he => hne (hgp y i hy ⟨hb₁.le, hb₂⟩ ?_),
      fun hne e => hne (e ▸ hb₃)⟩
    rw [he, hb₃]
  have hT : [i] = List.ofFn fun j => strand ((L.eventAt a).below j) := by
    refine List.ext_getElem (by simp [hsrc]) fun m hm hm' => ?_
    obtain rfl : m = 0 := by simpa using hm
    simp [i, j₀]
  have hT' : [i] = List.ofFn fun j => strand ((L.eventAt a).above j) := by
    refine List.ext_getElem (by simp [htgt]) fun m hm hm' => ?_
    obtain rfl : m = 0 := by simpa using hm
    simp [← hii, j₁]
  have hl : l.Perm (A ++ [i] ++ B) := by simpa using hperm
  have hcA : ∀ y ∈ A ++ i :: B, ContinuousAt (C.place y) h := fun y hy =>
    (hc y (hperm.mem_iff.2 hy)).continuousAt (Icc_mem_nhds hS.lt_height hS.height_lt)
  obtain ⟨δ₀, hδ₀, hcut⟩ := hL.exists_isSlabSize hS
  filter_upwards [hR.eventually_orderedWord hL hs hD hS hAB hord
      (fun y hy => hcx ▸ (ho'.2.2 y hy).1) (fun y hy => hcx ▸ ho'.2.1.1 y hy) hq hl hl
      (fun y hy => (hc y hy).mono (Icc_subset_Icc_right hS.height_lt.le))
      (fun y hy => (hc y hy).mono (Icc_subset_Icc_left hS.lt_height.le)) hT hT'
      (.of_forall fun _ => List.pairwise_singleton _ _)
      (.of_forall fun _ => List.pairwise_singleton _ _),
    Chart.eventually_isOrdered_near ho hcA, Ioc_mem_nhdsGT hδ₀] with δ ⟨w, hw, hwe⟩ hnear hδ
  refine ⟨w, hw, ?_⟩
  have hcut := hcut δ hδ
  have h₁ : p ≤ h - δ := by linarith [hcut.lt_below]
  have h₂ : h + δ ≤ q := by linarith [hcut.lt_above]
  have h₃ : h - δ ≤ h + δ := by linarith [hδ.1]
  have hm₁ : h - δ ∈ Icc p q := ⟨h₁, h₃.trans h₂⟩
  have hm₂ : h + δ ∈ Icc p q := ⟨h₁.trans h₃, h₂⟩
  have hγ := C.continuousOn_levelOn hc
  have hF := (Chart.follows_levelOn hperm hn hc hlev).mono h₁ h₂
  have hnil := (hF.wordIsotopic_nil (Coupon := Coupon) h₃ hnear).cast
    (hF.levelEnds_eq ⟨le_rfl, h₃⟩ (hnear _ ⟨le_rfl, h₃⟩)).symm
    (hF.levelEnds_eq ⟨h₃, le_rfl⟩ (hnear _ ⟨h₃, le_rfl⟩)).symm
  have e₁ : (L.eventAt a).event.drawnWord = [] := by rw [hg]; rfl
  simp only [e₁, List.map_nil, List.append_nil] at hwe
  refine hwe.trans ?_
  have hfree : ∀ {r}, r ∈ Icc p q → r ≠ h → ∀ b, L.height b ≠ r := fun hr hne =>
    hS.height_ne hr hne
  have hpq := hS.lt_height.trans hS.height_lt
  have ep := (hR.endsAt_eq hL hs hD ⟨hS.neg_one_le, hpq.trans hq⟩
    (hfree ⟨le_rfl, hpq.le⟩ hS.lt_height.ne) hn fun y =>
      ⟨fun hy => ⟨(hspan y hy).1, hpq.trans_le (hspan y hy).2⟩,
        fun hy => hlist y (hy.1.trans hpq.le) hy.2.le⟩).1
  have eq' := (hR.endsAt_eq hL hs hD ⟨hS.neg_one_le.trans hpq.le, hq⟩
    (hfree ⟨hpq.le, le_rfl⟩ hS.height_lt.ne') hn fun y =>
      ⟨fun hy => ⟨(hspan y hy).1.trans hpq.le, ?_⟩,
        fun hy => hlist y hy.1 (hpq.le.trans hy.2.le)⟩).1
  · rw [ep, eq']
    have j₁ := wordIsotopic_levelWord_append (Coupon := Coupon) (e := C.endOn l) h₃ h₂
      (hγ.mono (Icc_subset_Icc_left h₁)) fun s hs' => hlev s ⟨h₁.trans hs'.1, hs'.2⟩
    have j₂ := wordIsotopic_levelWord_append (Coupon := Coupon) (e := C.endOn l) h₁
      (h₃.trans h₂) hγ hlev
    have p₁ := isPath_levelWord (Coupon := Coupon) (e := C.endOn l) h₁
      (hγ.mono (Icc_subset_Icc_right hm₁.2)) fun s hs' => hlev s ⟨hs'.1, hs'.2.trans hm₁.2⟩
    have p₂ := isPath_levelWord (Coupon := Coupon) (e := C.endOn l) h₂
      (hγ.mono (Icc_subset_Icc_left hm₂.1)) fun s hs' => hlev s ⟨hm₂.1.trans hs'.1, hs'.2⟩
    have key := (hnil.symm.appendRight p₂).trans j₁
    simpa using (key.appendLeft p₁).trans j₂
  · rcases (hspan y hy).2.lt_or_eq with hlt' | heq
    · exact hlt'
    · obtain ⟨b, hb, -⟩ := hR.exists_node_at_end hs (hlt y) (.inr rfl)
        (heq ▸ ⟨by linarith [hS.neg_one_le], hq⟩)
      exact absurd (hb.trans heq.symm) (hfree ⟨hpq.le, le_rfl⟩ hS.height_lt.ne' b)

end Layout

end Canon.Skein.RibbonLevel

end
