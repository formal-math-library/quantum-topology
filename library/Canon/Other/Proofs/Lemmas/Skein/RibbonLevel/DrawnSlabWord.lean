import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CutFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChartStable
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnPass
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventWord

/-!
# The word of a slab read on a chart

The slab of a passed vertex has the word of the standard path of its strands, and a slab with an
event whose strands keep their order on either side has the drawn word of that event.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_slabWord_of_eventually`
* `Canon.Skein.RibbonLevel.Layout.IsRead.wordIsotopic_slabWord_passed`,
  `Canon.Skein.RibbonLevel.Layout.IsRead.wordIsotopic_slabWord_event`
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

/-- Strands from left to right make a level. -/
theorem IsOrdered.isLevel_levelOn {y : ℝ} {l : List (Fin C.size)} (h : C.IsOrdered y l) :
    IsLevel (C.levelOn l y) :=
  ⟨fun i j e => Subtype.ext (List.inj_on_of_nodup_map
    (List.pairwise_map.2 (h.imp ne_of_lt) : (l.map fun x => C.place x y 0).Nodup) i.2 j.2
    (congrArg Prod.fst e)), fun _ => drawnFrame_ne_zero _⟩

/-- The standard path of strands in one order has no word. -/
theorem wordIsotopic_levelOn_nil {l : List (Fin C.size)} {p q : ℝ} (hpq : p ≤ q)
    (hc : ∀ i ∈ l, ContinuousOn (C.place i) (Icc p q))
    (ho : ∀ s ∈ Icc p q, C.IsOrdered s l) :
    WordIsotopic (Coupon := Coupon) (l.map C.strandEnd) (l.map C.strandEnd)
      (levelWord (C.endOn l) (C.levelOn l) p q) [] :=
  (follows_levelOn (List.Perm.refl l) (ho p (left_mem_Icc.2 hpq)).nodup hc
    fun s hs => (ho s hs).isLevel_levelOn).wordIsotopic_nil hpq ho

/-- A strand is continuous on every interval inside its own. -/
theorem IsGraphs.continuousOn (hG : C.IsGraphs) {i : Fin C.size} {r r' : ℝ} (h : C.lo i ≤ r)
    (h' : r' ≤ C.hi i) : ContinuousOn (C.place i) (Icc r r') :=
  (hG i).2.1.mono (Icc_subset_Icc h h')

end Chart

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

/-- If for small cuts some word of the cluster gives `v`, the slab gives `v`. -/
theorem IsAdmissible.wordIsotopic_slabWord_of_eventually (hL : L.IsAdmissible) {a : S.EventNode}
    {p q : ℝ} (hS : L.IsSlab a p q) (hq : q < 1) {v : List (Slice κ Coupon)}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ w,
      (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a)) w ∧
        WordIsotopic (L.endsAt p) (L.endsAt q)
          (levelWord (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.belowPath a (L.eventAt a) δ) p (L.height a) ++ w ++
            levelWord (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.abovePath a (L.eventAt a) δ) (L.height a) q) v) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a) v := by
  obtain ⟨δ₀, hδ₀, hcut⟩ := hL.exists_isSlabSize hS
  obtain ⟨δ, ⟨w, hw, hwv⟩, hδ⟩ := (h.and (Ioc_mem_nhdsGT hδ₀)).exists
  refine (hL.wordIsotopic_slabWord hS hq ⟨hδ.1, fun d hd => hcut d ⟨hd.1, hd.2.trans hδ.2⟩⟩).trans
    (.trans ?_ hwv)
  have hc := hcut δ hδ
  have hγ : Continuous fun s => L.belowPath a (L.eventAt a) δ s := by
    refine continuous_pi fun i => ?_
    rcases i with k | j <;> simp only [belowPath, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have pb := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
    hS.lt_height.le hγ.continuousOn hc.isLevel_below
  have hγ' : Continuous fun s => L.abovePath a (L.eventAt a) δ s := by
    refine continuous_pi fun i => ?_
    rcases i with k | j <;> simp only [abovePath, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have pa := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
    hS.height_lt.le hγ'.continuousOn hc.isLevel_above
  rw [belowPath_height hc.pos.le] at pb
  rw [abovePath_height hc.pos.le] at pa
  have hcl : (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a))
      ((L.clusterAt a (L.eventAt a) δ).word (L.crossingEnd (L.height a))) :=
    Classical.epsilon_spec hc.isValid.exists_isWord
  rw [levelEnds_belowPath_start hL hS hc.lt_below] at pb
  rw [levelEnds_abovePath_end hL hS hq hc.lt_above] at pa
  simpa [cutWord] using ((hcl.wordIsotopic hw).appendRight pa).appendLeft pb

variable (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes) (hD : L.IsFramedLeft)
  (hreg : L.IsRegular) (hlt : ∀ i, C.lo i < C.hi i) (hG : C.IsGraphs)
  {a : S.EventNode} {p q : ℝ} (hS : L.IsSlab a p q) (hq : q < 1)
include hR hL hs hD hG hlt hS hq

omit hL hD hG hS hq in
/-- A strand that reaches up to a height where no vertex or coupon is goes on beyond it. -/
theorem IsRead.lt_hi_of_free {i : Fin C.size} {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (free : ∀ b, L.height b ≠ r) (h : r ≤ C.hi i) : r < C.hi i := by
  refine h.lt_of_ne fun e => ?_
  obtain ⟨b, hb, -⟩ := hR.exists_node_at_end hs (hlt i) (.inr rfl) (e ▸ hr)
  exact free b (hb.trans e.symm)

include hreg in
/-- A passed vertex gives the standard path of its strands. -/
theorem IsRead.wordIsotopic_slabWord_passed {x : TangleEnd κ}
    (hg : (L.eventAt a).event = .pass x) (hgp : C.IsApart (L.height a))
    {l : List (Fin C.size)} (hn : l.Nodup) (hspan : C.IsSpanning p q l)
    (hlist : ∀ i, C.lo i ≤ q → p ≤ C.hi i → i ∈ l)
    (hlev : ∀ s ∈ Icc p q, IsLevel (C.levelOn l s)) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a)
      (levelWord (Coupon := Coupon) (C.endOn l) (C.levelOn l) p q) :=
  hL.wordIsotopic_slabWord_of_eventually hS hq (hR.eventually_passWord hL hs hD hreg hlt hg hgp hS
    hq hn hspan hlist (fun i hi => hG.continuousOn (hspan i hi).1 (hspan i hi).2) hlev)

variable {A B T T' : List (Fin C.size)}
  (hAB : ∀ x, x ∈ A ++ B ↔ ∃ k : L.Crossing (L.height a), strand k.1 = x)
  (hord : C.IsOrdered (L.height a) (A ++ B))
  (hA : ∀ x ∈ A, C.place x (L.height a) 0 < L.pos (Shape.eventNode a) 0)
  (hB : ∀ x ∈ B, L.pos (Shape.eventNode a) 0 < C.place x (L.height a) 0)
  (hT : ∀ x, x ∈ T ↔ ∃ j, strand ((L.eventAt a).below j) = x)
  (hT' : ∀ x, x ∈ T' ↔ ∃ j, strand ((L.eventAt a).above j) = x)
  (hspan : C.IsSpanning p (L.height a) (A ++ T ++ B))
  (hspan' : C.IsSpanning (L.height a) q (A ++ T' ++ B))
  (hlist : ∀ i, C.lo i ≤ p → p < C.hi i → i ∈ A ++ T ++ B)
  (hlist' : ∀ i, C.lo i ≤ q → q < C.hi i → i ∈ A ++ T' ++ B)
  (ho : ∀ t ∈ Ico p (L.height a), C.IsOrdered t (A ++ T ++ B))
  (ho' : ∀ t ∈ Ioc (L.height a) q, C.IsOrdered t (A ++ T' ++ B))
include hAB hord hA hB hT hT' hspan hspan' hlist hlist' ho ho'

omit hG hlt hord hA hB hT hT' hAB hspan' hlist' ho' hq in
/-- The ends below the event. -/
theorem IsRead.endsAt_below_event : L.endsAt p = (A ++ T ++ B).map C.strandEnd := by
  have hp := hS.lt_height
  refine (hR.endsAt_eq hL hs hD ⟨hS.neg_one_le, hp.trans_le ((hL.height_mem a).2.le)⟩
    (hS.height_ne (left_mem_Icc.2 (hp.trans hS.height_lt).le) hp.ne)
    (ho p ⟨le_rfl, hp⟩).nodup fun i =>
      ⟨fun hi => ⟨(hspan i hi).1, hp.trans_le (hspan i hi).2⟩, fun hi => hlist i hi.1 hi.2⟩).2
    (ho p ⟨le_rfl, hp⟩)

omit hG hord hA hB hT hT' hAB hspan hlist ho in
/-- The ends above the event. -/
theorem IsRead.endsAt_above_event : L.endsAt q = (A ++ T' ++ B).map C.strandEnd := by
  have hp := hS.height_lt
  have hq' : q ∈ Ioo (-1 : ℝ) 1 := ⟨(hL.height_mem a).1.trans hp, hq⟩
  have free := hS.height_ne (right_mem_Icc.2 (hS.lt_height.trans hp).le) hp.ne'
  refine (hR.endsAt_eq hL hs hD ⟨hq'.1.le, hq⟩ free (ho' q ⟨hp, le_rfl⟩).nodup fun i =>
      ⟨fun hi => ⟨(hspan' i hi).1.trans hp.le,
        hR.lt_hi_of_free hs hlt hq' free (hspan' i hi).2⟩, fun hi => hlist' i hi.1 hi.2⟩).2
    (ho' q ⟨hp, le_rfl⟩)

/-- An event between strands in fixed order gives the word of its cluster. -/
theorem IsRead.wordIsotopic_slabWord_event {v : List (Slice κ Coupon)}
    (hpath : IsPath ((A ++ T ++ B).map C.strandEnd) v ((A ++ T' ++ B).map C.strandEnd))
    (hv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (L.clusterAt a (L.eventAt a) δ).IsDrawn (L.crossingEnd (L.height a)) →
        ∃ w, (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a)) w ∧
          WordIsotopic
            (levelEnds (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.clusterAt a (L.eventAt a) δ).belowLevel)
            (levelEnds (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.clusterAt a (L.eventAt a) δ).aboveLevel) w v) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a) v := by
  set h := L.height a
  have ep := hR.endsAt_below_event hL hs hD hS hspan hlist ho
  have eq' := hR.endsAt_above_event hL hs hD hlt hS hq hspan' hlist' ho'
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < h - p ∧ δ < q - h :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.2 hS.lt_height))).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.2 hS.height_lt)))
  have middle : ∀ {t : ℝ} {U : List (Fin C.size)}, C.IsOrdered t (A ++ U ++ B) →
      C.IsOrdered t U := fun h' =>
    (List.pairwise_append.1 (List.pairwise_append.1 h').1).2.1
  refine hL.wordIsotopic_slabWord_of_eventually hS hq ?_
  filter_upwards [hR.eventually_cutSlab hL hs hD hS hAB hord hA hB hT hT'
      (by filter_upwards [hδ, self_mem_nhdsWithin] with δ hδ (hδ₀ : 0 < δ)
          exact middle (ho (h - δ) ⟨by linarith, by linarith⟩))
      (by filter_upwards [hδ, self_mem_nhdsWithin] with δ hδ (hδ₀ : 0 < δ)
          exact middle (ho' (h + δ) ⟨by linarith, by linarith⟩))
      hq (List.Perm.refl _) (List.Perm.refl _)
      (fun i hi => hG.continuousOn (hspan i hi).1 (hspan i hi).2)
      (fun i hi => hG.continuousOn (hspan' i hi).1 (hspan' i hi).2) hv,
    hδ, self_mem_nhdsWithin] with δ ⟨w, hw, hwv⟩ hδ (hδ₀ : 0 < δ)
  refine ⟨w, hw, hwv.trans ?_⟩
  have n₁ := Chart.wordIsotopic_levelOn_nil (Coupon := Coupon) (C := C) (l := A ++ T ++ B)
    (p := p) (q := h - δ) (by linarith)
    (fun i hi => hG.continuousOn (hspan i hi).1 ((by linarith : h - δ ≤ h).trans (hspan i hi).2))
    fun t ht => ho t ⟨ht.1, by linarith [ht.2]⟩
  have n₂ := Chart.wordIsotopic_levelOn_nil (Coupon := Coupon) (C := C) (l := A ++ T' ++ B)
    (p := h + δ) (q := q) (by linarith)
    (fun i hi => hG.continuousOn ((hspan' i hi).1.trans (by linarith)) (hspan' i hi).2)
    fun t ht => ho' t ⟨by linarith [ht.1], ht.2⟩
  rw [ep, eq']
  simpa using (n₁.appendRight hpath).append n₂

end Layout

end Canon.Skein.RibbonLevel

end
