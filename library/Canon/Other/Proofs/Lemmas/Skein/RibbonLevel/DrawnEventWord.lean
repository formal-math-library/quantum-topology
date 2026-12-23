import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnEvent

/-!
# The word of an event read on a chart

Near an event whose other strands are apart from it in `x` the word of the cut slab is that of the
strands below, the drawn slice of the event, and that of the strands above.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.eventually_cutSlab`,
  `Canon.Skein.RibbonLevel.Layout.IsRead.eventually_orderedCluster`
* `Canon.Skein.RibbonLevel.Layout.IsRead.eventually_orderedWord`: legs in the order of numbering.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

/-- The ends at which a word begins are determined by the word and those at which it stops. -/
theorem _root_.Canon.SlicedTangle.IsPath.src_ext {s s' t : List (TangleEnd κ)}
    {w : List (Slice κ Coupon)} (h : IsPath s w t) (h' : IsPath s' w t) : s = s' := by
  cases w with
  | nil => exact h.trans h'.symm
  | cons x w => exact h.1.symm.trans h'.1

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}
  (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes) (hD : L.IsFramedLeft)
  {a : S.EventNode} {p q : ℝ} (hS : L.IsSlab a p q)
include hR hL hs hD hS

omit hR hL hs hD hS in
/-- At the height of its event the path to it is the level just below the cluster. -/
theorem belowPath_height {δ : ℝ} (hδ : 0 ≤ δ) :
    L.belowPath a (L.eventAt a) δ (L.height a) = (L.clusterAt a (L.eventAt a) δ).belowLevel := by
  funext i
  rcases i with k | j
  · rfl
  · simp [belowPath, Cluster.belowLevel, Cluster.centre, Cluster.below, clusterAt,
      min_eq_right (by linarith : L.height a - δ ≤ L.height a)]

omit hR hL hs hD hS in
/-- At the height of its event the path from it is the level just above the cluster. -/
theorem abovePath_height {δ : ℝ} (hδ : 0 ≤ δ) :
    L.abovePath a (L.eventAt a) δ (L.height a) = (L.clusterAt a (L.eventAt a) δ).aboveLevel := by
  funext i
  rcases i with k | j
  · rfl
  · simp [abovePath, Cluster.aboveLevel, Cluster.centre, Cluster.above, clusterAt,
      max_eq_right (by linarith : L.height a ≤ L.height a + δ)]

omit hR hs hD in
/-- At the start of a slab the path to the event has the ends above that height. -/
theorem levelEnds_belowPath_start {δ : ℝ} (hδ : δ < L.height a - p) :
    levelEnds (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
      (L.belowPath a (L.eventAt a) δ p) = L.endsAt p := by
  rw [endsAt, ← levelEnds_comp (L.acrossEnd p) (belowEquiv hL hS) (hL.isLevel_acrossLevel
    fun b => hS.height_ne (left_mem_Icc.2 (hS.lt_height.trans hS.height_lt).le)
      hS.lt_height.ne b)]
  rw [show L.belowPath a (L.eventAt a) δ p = fun i => L.acrossLevel p (belowEquiv hL hS i) from
    funext fun i => belowPath_start hL hS hδ i]
  congr 1
  exact funext fun i => (acrossEnd_belowEquiv hL hS i).symm

omit hR hs hD in
/-- At the end of a slab the path from the event has the ends above that height. -/
theorem levelEnds_abovePath_end (hq : q < 1) {δ : ℝ} (hδ : δ < q - L.height a) :
    levelEnds (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
      (L.abovePath a (L.eventAt a) δ q) = L.endsAt q := by
  rw [endsAt, ← levelEnds_comp (L.acrossEnd q) (aboveEquiv hL hS hq) (hL.isLevel_acrossLevel
    fun b => hS.height_ne (right_mem_Icc.2 (hS.lt_height.trans hS.height_lt).le)
      hS.height_lt.ne' b)]
  rw [show L.abovePath a (L.eventAt a) δ q =
      fun i => L.acrossLevel q (aboveEquiv hL hS hq i) from
    funext fun i => abovePath_end hL hS hq hδ i]
  congr 1
  exact funext fun i => (acrossEnd_aboveEquiv hL hS hq i).symm

variable {A B : List (Fin C.size)}
  (hAB : ∀ x, x ∈ A ++ B ↔ ∃ k : L.Crossing (L.height a), strand k.1 = x)
  (hord : C.IsOrdered (L.height a) (A ++ B))
  (hA : ∀ x ∈ A, C.place x (L.height a) 0 < L.pos (Shape.eventNode a) 0)
  (hB : ∀ x ∈ B, L.pos (Shape.eventNode a) 0 < C.place x (L.height a) 0)
include hAB hord hA hB

omit hs hD hAB hord hA hB in
/-- Segments through the height of an event lie on different strands. -/
theorem IsRead.crossing_strand_injective {k k' : L.Crossing (L.height a)}
    (e : strand k.1 = strand k'.1) : k = k' := by
  have hp : p ∈ Icc p q := left_mem_Icc.2 (hS.lt_height.trans hS.height_lt).le
  exact Subtype.ext (hR.strand_injective hL (hS.reaches_crossing k hp)
    (hS.reaches_crossing k' hp) (hS.height_ne hp hS.lt_height.ne) e)

omit hs hD hA hB in
/-- The segments through the height of the event are apart in `x`. -/
theorem IsRead.injective_others :
    Function.Injective fun k : L.Crossing (L.height a) => (L.levelAt (L.height a) k).1.1 := by
  intro k k' e
  refine hR.crossing_strand_injective hL hS (List.inj_on_of_nodup_map
    (f := fun x => C.place x (L.height a) 0)
    (List.pairwise_map.2 (hord.imp ne_of_lt)) ((hAB _).2 ⟨k, rfl⟩) ((hAB _).2 ⟨k', rfl⟩) ?_)
  simpa [hR.place_x (L.reaches_of_crossing k), hR.place_x (L.reaches_of_crossing k'), levelAt]
    using e

omit hs hD in
/-- Legs from left to right in their numbering: the cluster gives the drawn word of its event
between the other strands. -/
theorem IsRead.eventually_orderedCluster
    (hTord : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      C.IsOrdered (L.height a - δ) (List.ofFn fun j => strand ((L.eventAt a).below j)))
    (hTord' : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      C.IsOrdered (L.height a + δ) (List.ofFn fun j => strand ((L.eventAt a).above j))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (L.clusterAt a (L.eventAt a) δ).IsDrawn (L.crossingEnd (L.height a)) →
        ∃ w, (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a)) w ∧
          WordIsotopic
            (levelEnds (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.clusterAt a (L.eventAt a) δ).belowLevel)
            (levelEnds (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.clusterAt a (L.eventAt a) δ).aboveLevel) w
            ((L.eventAt a).event.drawnWord.map
              (Slice.whisker · (A.map C.strandEnd) (B.map C.strandEnd))) := by
  have hc := hR.injective_others hL hS hAB hord
  filter_upwards [hTord, hTord', Ioo_mem_nhdsGT (sub_pos.2 hS.lt_height),
    Ioo_mem_nhdsGT (sub_pos.2 hS.height_lt)] with δ h₁ h₂ h₃ h₄ hdr
  have hb : StrictMono fun j => ((L.clusterAt a (L.eventAt a) δ).below j).1.1 := fun i j hij => by
    rw [Chart.IsOrdered, List.pairwise_ofFn] at h₁
    have := h₁ hij
    rw [hR.place_x (hS.reaches_below hL i ⟨by linarith [h₃.2], by linarith [h₃.1]⟩),
      hR.place_x (hS.reaches_below hL j ⟨by linarith [h₃.2], by linarith [h₃.1]⟩)] at this
    exact sub_lt_sub_right this _
  have ha : StrictMono fun j => ((L.clusterAt a (L.eventAt a) δ).above j).1.1 := fun i j hij => by
    rw [Chart.IsOrdered, List.pairwise_ofFn] at h₂
    have := h₂ hij
    rw [hR.place_x (hS.reaches_above hL i ⟨by linarith [h₄.1], by linarith [h₄.2]⟩),
      hR.place_x (hS.reaches_above hL j ⟨by linarith [h₄.1], by linarith [h₄.2]⟩)] at this
    exact sub_lt_sub_right this _
  obtain ⟨he₁, he₂⟩ := hR.ends_clusterAt hc hAB hord hA hB δ
  obtain ⟨w, hw, hwe⟩ := hdr.exists_isWord hb ha
  refine ⟨w, hw, ?_⟩
  rwa [Cluster.paddedWord, he₁, he₂] at hwe

variable {T T' : List (Fin C.size)}
  (hT : ∀ x, x ∈ T ↔ ∃ j, strand ((L.eventAt a).below j) = x)
  (hT' : ∀ x, x ∈ T' ↔ ∃ j, strand ((L.eventAt a).above j) = x)
  (hTord : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.IsOrdered (L.height a - δ) T)
  (hTord' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.IsOrdered (L.height a + δ) T')
  (hq : q < 1) {l l' : List (Fin C.size)} (hl : l.Perm (A ++ T ++ B))
  (hl' : l'.Perm (A ++ T' ++ B))
  (hcont : ∀ x ∈ l, ContinuousOn (C.place x) (Icc p (L.height a)))
  (hcont' : ∀ x ∈ l', ContinuousOn (C.place x) (Icc (L.height a) q))
include hT hT' hTord hTord' hq hl hl' hcont hcont'

/-- The word of a cut slab, given the word of its cluster. -/
theorem IsRead.eventually_cutSlab {v : List (Slice κ Coupon)}
    (hv : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (L.clusterAt a (L.eventAt a) δ).IsDrawn (L.crossingEnd (L.height a)) →
        ∃ w, (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a)) w ∧
          WordIsotopic
            (levelEnds (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.clusterAt a (L.eventAt a) δ).belowLevel)
            (levelEnds (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.clusterAt a (L.eventAt a) δ).aboveLevel) w v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ w,
      (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a)) w ∧
        WordIsotopic (Coupon := Coupon) (L.endsAt p) (L.endsAt q)
          (levelWord (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.belowPath a (L.eventAt a) δ) p (L.height a) ++ w ++
            levelWord (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.abovePath a (L.eventAt a) δ) (L.height a) q)
          (levelWord (C.endOn l) (C.levelOn l) p (L.height a - δ) ++ v ++
            levelWord (C.endOn l') (C.levelOn l') (L.height a + δ) q) := by
  have hx := hR.injective_others hL hS hAB hord
  have hc : ∀ k, (L.levelAt (L.height a) k).1.1 ≠ L.pos (Shape.eventNode a) 0 := fun k e => by
    have hk := hR.place_x (L.reaches_of_crossing k)
    rcases List.mem_append.1 ((hAB _).2 ⟨k, rfl⟩) with h | h
    · exact (hA _ h).ne (hk.trans e)
    · exact (hB _ h).ne (hk.trans e).symm
  obtain ⟨δ₀, hδ₀, hcut⟩ := hL.exists_isSlabSize hS
  filter_upwards [hR.eventually_below hL hs hD hS hx hc hAB hord hA hB hT hTord hl hcont,
    hR.eventually_above hL hs hD hS hx hc hAB hord hA hB hT' hTord' hq hl' hcont',
    IsRead.eventually_isDrawn (L := L) hL hs hD hS hx hc, hv, Ioc_mem_nhdsGT hδ₀]
    with δ hb ha hdr hvδ hδ'
  have hcut := hcut δ hδ'
  obtain ⟨w, hw, hwv⟩ := hvδ hdr
  refine ⟨w, hw, ?_⟩
  have hγ : Continuous fun s => L.belowPath a (L.eventAt a) δ s := by
    refine continuous_pi fun i => ?_
    rcases i with k | j <;> simp only [belowPath, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hγ' : Continuous fun s => L.abovePath a (L.eventAt a) δ s := by
    refine continuous_pi fun i => ?_
    rcases i with k | j <;> simp only [abovePath, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have pb := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
    hS.lt_height.le hγ.continuousOn hcut.isLevel_below
  have pa := isPath_levelWord (Coupon := Coupon)
    (e := Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
    hS.height_lt.le hγ'.continuousOn hcut.isLevel_above
  rw [belowPath_height hδ'.1.le] at pb
  rw [abovePath_height hδ'.1.le] at pa
  rw [levelEnds_belowPath_start hL hS hcut.lt_below] at pb
  rw [levelEnds_abovePath_end hL hS hq hcut.lt_above] at pa
  rw [← hb.isPath_left.tgt_unique pb, ← ha.isPath_left.src_ext pa] at hwv
  exact (hb.append hwv).append ha

omit hT hT' hTord hTord' in
/-- Legs from left to right in their numbering: the event gives its drawn word between the
other strands. -/
theorem IsRead.eventually_orderedWord
    (hTeq : T = List.ofFn fun j => strand ((L.eventAt a).below j))
    (hTeq' : T' = List.ofFn fun j => strand ((L.eventAt a).above j))
    (hTord : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.IsOrdered (L.height a - δ) T)
    (hTord' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.IsOrdered (L.height a + δ) T') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ w,
      (L.clusterAt a (L.eventAt a) δ).IsWord (L.crossingEnd (L.height a)) w ∧
        WordIsotopic (Coupon := Coupon) (L.endsAt p) (L.endsAt q)
          (levelWord (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.belowPath a (L.eventAt a) δ) p (L.height a) ++ w ++
            levelWord (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
              (L.abovePath a (L.eventAt a) δ) (L.height a) q)
          (levelWord (C.endOn l) (C.levelOn l) p (L.height a - δ) ++
              (L.eventAt a).event.drawnWord.map
                (Slice.whisker · (A.map C.strandEnd) (B.map C.strandEnd)) ++
            levelWord (C.endOn l') (C.levelOn l') (L.height a + δ) q) := by
  refine hR.eventually_cutSlab hL hs hD hS hAB hord hA hB
    (fun x => by simp [hTeq, List.mem_ofFn, eq_comm])
    (fun x => by simp [hTeq', List.mem_ofFn, eq_comm]) hTord hTord' hq hl hl' hcont hcont' ?_
  subst hTeq hTeq'
  exact hR.eventually_orderedCluster hL hS hAB hord hA hB hTord hTord'

end Layout

end Canon.Skein.RibbonLevel

end
