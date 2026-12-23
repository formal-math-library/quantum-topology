import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnCluster
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSegments

/-!
# Slabs of a layout read on a chart

When at the height of an event the other strands are apart in `x` from each other and from the
event, they keep their sides for a short while. For a small cut the cluster of the event is then
drawn, and the paths to it and from it have the words of the standard paths of their strands.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.eventually_isDrawn`: the cluster is drawn.
* `Canon.Skein.RibbonLevel.Layout.IsRead.eventually_below`,
  `Canon.Skein.RibbonLevel.Layout.IsRead.eventually_above`: the paths at the two sides.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

/-- Continuous functions in strict order at a time are in strict order near it. -/
theorem eventually_forall_lt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {h : ℝ}
    (hfg : f h < g h) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (h - δ) (h + δ), ∀ t ∈ Icc (h - δ) (h + δ), f s < g t := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((isOpen_lt (hf.comp continuous_fst) (hg.comp continuous_snd)).mem_nhds
      (x := (h, h)) hfg)
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ s hs t ht
  refine hball (y := (s, t)) ?_
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith [hs.1, hδ.2], by linarith [hs.2, hδ.2]⟩, by linarith [ht.1, hδ.2],
    by linarith [ht.2, hδ.2]⟩

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

/-- The coordinate `x` of a segment is continuous in the height. -/
theorem continuous_levelPoint_x (L : Layout S) (k : Fin S.numSegments) :
    Continuous fun s => (L.levelPoint k s s).1.1 :=
  ((L.continuous_levelPoint k).comp (continuous_id.prodMk continuous_id)).fst.fst

variable (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes) (hD : L.IsFramedLeft)
  {a : S.EventNode} {p q : ℝ} (hS : L.IsSlab a p q)
include hR hL hs hD hS

omit hR hL hD hS in
/-- A segment through the height of an event keeps to its side of the event and of the others. -/
theorem eventually_sides (hc : ∀ k, (L.levelAt (L.height a) k).1.1 ≠ L.pos (Shape.eventNode a) 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (L.height a - δ) (L.height a + δ),
      ∀ t ∈ Icc (L.height a - δ) (L.height a + δ), ∀ k : L.Crossing (L.height a),
        (∀ k' : L.Crossing (L.height a),
          (L.levelAt (L.height a) k).1.1 < (L.levelAt (L.height a) k').1.1 →
            (L.levelPoint k.1 s s).1.1 < (L.levelPoint k'.1 t t).1.1) ∧
        ∀ k' b, S.node k' b = Shape.eventNode a →
          ((L.levelAt (L.height a) k).1.1 < L.pos (Shape.eventNode a) 0 →
            (L.levelPoint k.1 s s).1.1 < (L.levelPoint k' t t).1.1) ∧
          (L.pos (Shape.eventNode a) 0 < (L.levelAt (L.height a) k).1.1 →
            (L.levelPoint k' t t).1.1 < (L.levelPoint k.1 s s).1.1) ∧
          |(L.levelPoint k' t t).1.1 - L.pos (Shape.eventNode a) 0| <
            |(L.levelAt (L.height a) k).1.1 - L.pos (Shape.eventNode a) 0| := by
  have hX := L.continuous_levelPoint_x
  have hnode : ∀ k' b, S.node k' b = Shape.eventNode a →
      (L.levelPoint k' (L.height a) (L.height a)).1.1 = L.pos (Shape.eventNode a) 0 :=
    fun k' b hb => by
      have e := L.levelPoint_fst_node (hs k') b (L.height a)
      rw [hb, ← L.height_eq] at e
      rw [e]; rfl
  set h := L.height a
  set cx := L.pos (Shape.eventNode a) 0
  have ho : ∀ k k' : L.Crossing h, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (L.levelAt h k).1.1 < (L.levelAt h k').1.1 → ∀ s ∈ Icc (h - δ) (h + δ),
        ∀ t ∈ Icc (h - δ) (h + δ), (L.levelPoint k.1 s s).1.1 < (L.levelPoint k'.1 t t).1.1 :=
    fun k k' => eventually_imp_distrib_left.2 fun hlt =>
      eventually_forall_lt (hX k.1) (hX k'.1) (h := h) hlt
  have hl : ∀ (k : L.Crossing h) k' b, ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.node k' b = Shape.eventNode a →
      (L.levelAt h k).1.1 < cx → ∀ s ∈ Icc (h - δ) (h + δ), ∀ t ∈ Icc (h - δ) (h + δ),
        (L.levelPoint k.1 s s).1.1 < (L.levelPoint k' t t).1.1 :=
    fun k k' b => eventually_imp_distrib_left.2 fun hb => eventually_imp_distrib_left.2 fun hlt =>
      eventually_forall_lt (hX k.1) (hX k') (h := h) (by rw [hnode k' b hb]; exact hlt)
  have hr : ∀ (k : L.Crossing h) k' b, ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.node k' b = Shape.eventNode a →
      cx < (L.levelAt h k).1.1 → ∀ s ∈ Icc (h - δ) (h + δ), ∀ t ∈ Icc (h - δ) (h + δ),
        (L.levelPoint k' s s).1.1 < (L.levelPoint k.1 t t).1.1 :=
    fun k k' b => eventually_imp_distrib_left.2 fun hb => eventually_imp_distrib_left.2 fun hlt =>
      eventually_forall_lt (hX k') (hX k.1) (h := h) (by rw [hnode k' b hb]; exact hlt)
  have hd : ∀ (k : L.Crossing h) k' b, ∀ᶠ δ in 𝓝[>] (0 : ℝ), S.node k' b = Shape.eventNode a →
      ∀ s ∈ Icc (h - δ) (h + δ), ∀ _t ∈ Icc (h - δ) (h + δ),
        |(L.levelPoint k' s s).1.1 - cx| < |(L.levelAt h k).1.1 - cx| :=
    fun k k' b => eventually_imp_distrib_left.2 fun hb =>
      eventually_forall_lt (f := fun t => |(L.levelPoint k' t t).1.1 - cx|)
        ((hX k').sub continuous_const).abs continuous_const (h := h)
        (g := fun _ => |(L.levelAt h k).1.1 - cx|)
        (by simpa [hnode k' b hb] using sub_ne_zero.2 (hc k))
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun k' => ho k k',
    eventually_all.2 fun k => eventually_all.2 fun k' => eventually_all.2 fun b => hl k k' b,
    eventually_all.2 fun k => eventually_all.2 fun k' => eventually_all.2 fun b => hr k k' b,
    eventually_all.2 fun k => eventually_all.2 fun k' => eventually_all.2 fun b => hd k k' b]
    with δ h₁ h₂ h₃ h₄ s hs' t ht k
  exact ⟨fun k' hlt => h₁ k k' hlt s hs' t ht, fun k' b hb =>
    ⟨fun hlt => h₂ k k' b hb hlt s hs' t ht,
    fun hlt => h₃ k k' b hb hlt t ht s hs', h₄ k k' b hb t ht t ht⟩⟩

variable (hx : Function.Injective fun k : L.Crossing (L.height a) =>
    (L.levelAt (L.height a) k).1.1)
  (hc : ∀ k, (L.levelAt (L.height a) k).1.1 ≠ L.pos (Shape.eventNode a) 0)
include hx hc

omit hR in
/-- The cluster of the event with a small cut is drawn. -/
theorem IsRead.eventually_isDrawn : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (L.clusterAt a (L.eventAt a) δ).IsDrawn (L.crossingEnd (L.height a)) := by
  obtain ⟨δ₀, hδ₀, hcut⟩ := hL.exists_isSlabSize hS
  filter_upwards [eventually_sides hs hc, Ioc_mem_nhdsGT hδ₀] with δ hδ hδ'
  have hmem : ∀ {r}, r = L.height a - δ ∨ r = L.height a + δ ∨ r = L.height a →
      r ∈ Icc (L.height a - δ) (L.height a + δ) := fun {r} h => by
    rcases h with rfl | rfl | rfl <;> constructor <;> linarith [hδ'.1]
  have side := fun t ht k => (hδ _ (hmem (.inr (.inr rfl))) t ht k).2
  have hcut := hcut δ hδ'
  refine ⟨hcut.isValid, fun k => hD.levelPoint_left (L.reaches_of_crossing k) (L.height a), hx,
    fun k j => ?_, fun k j => ?_, hc, fun j => ?_, fun j => ?_⟩
  · obtain ⟨b, hb⟩ := L.exists_end_below a j
    exact (side _ (hmem (.inl rfl)) k _ b hb).2.2
  · obtain ⟨b, hb⟩ := L.exists_end_above a j
    exact (side _ (hmem (.inr (.inl rfl))) k _ b hb).2.2
  · rw [← hL.segmentEnd_below a j]
    exact hD.levelPoint_left (hS.reaches_below hL j ⟨hS.lt_height.le, le_rfl⟩) (L.height a - δ)
  · rw [← hL.segmentEnd_above a j]
    exact hD.levelPoint_left (hS.reaches_above hL j ⟨le_rfl, hS.height_lt.le⟩) (L.height a + δ)

omit hL hs hD hS hx hc in
/-- The place of a segment is that of its strand. -/
theorem IsRead.place_x {k : Fin S.numSegments} {s : ℝ} (hk : L.Reaches k s) :
    C.place (strand k) s 0 = (L.levelPoint k s s).1.1 := by
  rw [hR.levelPoint_fst hk]; rfl

variable {A B : List (Fin C.size)}
  (hAB : ∀ x, x ∈ A ++ B ↔ ∃ k : L.Crossing (L.height a), strand k.1 = x)
  (hord : C.IsOrdered (L.height a) (A ++ B))
  (hA : ∀ x ∈ A, C.place x (L.height a) 0 < L.pos (Shape.eventNode a) 0)
  (hB : ∀ x ∈ B, L.pos (Shape.eventNode a) 0 < C.place x (L.height a) 0)
include hAB hord hA hB

omit hL hs hD hS hc in
/-- The other strands left and right of the event. -/
theorem IsRead.ends_clusterAt (δ : ℝ) :
    (L.clusterAt a (L.eventAt a) δ).leftEnds (L.crossingEnd (L.height a)) = A.map C.strandEnd ∧
      (L.clusterAt a (L.eventAt a) δ).rightEnds (L.crossingEnd (L.height a)) =
        B.map C.strandEnd := by
  have hpl : ∀ k : L.Crossing (L.height a),
      C.place (strand k.1) (L.height a) 0 = (L.levelAt (L.height a) k).1.1 := fun k =>
    hR.place_x (L.reaches_of_crossing k)
  have key : (listing (L.levelAt (L.height a))).map (fun k => strand k.1) = A ++ B := by
    refine List.Perm.eq_of_pairwise (le := fun x y => C.place x (L.height a) 0 <
        C.place y (L.height a) 0) (fun x y _ _ h h' => absurd h h'.not_gt) ?_ hord
      ((List.perm_ext_iff_of_nodup ?_ hord.nodup).2 fun x => ?_)
    · refine List.pairwise_map.2 ((List.Pairwise.and_mem.1 ((pairwise_listing _).and
        (nodup_listing _))).imp fun {k k'} h => ?_)
      obtain ⟨-, -, h, hne⟩ := h
      rw [hpl, hpl]
      simp only [leftOf, decide_eq_true_eq] at h
      exact h.resolve_right fun h' => hne (hx h'.1)
    · refine (nodup_listing _).map fun k k' h => hx ?_
      simp only [← hpl, h]
    · simp [hAB, mem_listing]
  have main : ∀ (P : ℝ → Bool),
      ((listing (L.levelAt (L.height a))).filter fun k =>
          P (L.levelAt (L.height a) k).1.1).map (L.crossingEnd (L.height a)) =
        ((A ++ B).filter fun x => P (C.place x (L.height a) 0)).map C.strandEnd := fun P => by
    rw [← key, List.filter_map, List.map_map]
    simp only [Function.comp_def, hpl]
    exact List.map_congr_left fun k _ => (hR.strandEnd k.1).symm
  refine ⟨(main fun r => decide (r < L.pos (Shape.eventNode a) 0)).trans ?_,
    (main fun r => decide (L.pos (Shape.eventNode a) 0 < r)).trans ?_⟩ <;>
    rw [List.filter_append]
  · rw [List.filter_eq_self.2 fun x hx' => by simpa using hA x hx',
      List.filter_eq_nil_iff.2 fun x hx' => by simpa using (hB x hx').le, List.append_nil]
  · rw [List.filter_eq_nil_iff.2 fun x hx' => by simpa using (hA x hx').le,
      List.filter_eq_self.2 fun x hx' => by simpa using hB x hx', List.nil_append]

/-- The path up to a drawn event: that of the strands, and at the end they are in their order. -/
theorem IsRead.eventually_below {T : List (Fin C.size)}
    (hT : ∀ x, x ∈ T ↔ ∃ j, strand ((L.eventAt a).below j) = x)
    (hTord : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.IsOrdered (L.height a - δ) T) {l : List (Fin C.size)}
    (hl : l.Perm (A ++ T ++ B))
    (hcont : ∀ x ∈ l, ContinuousOn (C.place x) (Icc p (L.height a))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), WordIsotopic (Coupon := Coupon) (L.endsAt p)
      ((A ++ T ++ B).map C.strandEnd)
      (levelWord (Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
        (L.belowPath a (L.eventAt a) δ) p (L.height a))
      (levelWord (C.endOn l) (C.levelOn l) p (L.height a - δ)) := by
  obtain ⟨δ₀, hδ₀, hcut⟩ := hL.exists_isSlabSize hS
  filter_upwards [eventually_sides hs hc, Ioc_mem_nhdsGT hδ₀, hTord] with δ hδ hδ' hTδ
  have hcut := hcut δ hδ'
  have hmin := hcut.lt_below
  set h := L.height a
  set σ : L.Crossing h ⊕ Fin (L.eventAt a).event.src.length → Fin S.numSegments :=
    Sum.elim Subtype.val (L.eventAt a).below
  have hσ : Function.Injective σ := fun i j e =>
    (belowEquiv hL hS).injective (Subtype.ext (by simpa [coe_belowEquiv] using e))
  have hmem : h - δ ∈ Icc p h := ⟨by linarith, by linarith [hδ'.1]⟩
  have reach : ∀ s ∈ Icc p h, ∀ i, L.Reaches (σ i) s := fun s hs' i => by
    rcases i with k | j
    · exact hS.reaches_crossing k ⟨hs'.1, hs'.2.trans hS.height_lt.le⟩
    · exact hS.reaches_below hL j hs'
  have hreachL : ∀ k : L.Crossing h, L.Reaches k.1 (h - δ) := fun k => reach _ hmem (.inl k)
  have hreachR : ∀ j, L.Reaches ((L.eventAt a).below j) (h - δ) := fun j => reach _ hmem (.inr j)
  have hord' : C.IsOrdered (h - δ) (A ++ T ++ B) := by
    have hm : h - δ ∈ Icc (h - δ) (h + δ) := ⟨le_rfl, by linarith [hδ'.1]⟩
    have hAB' : C.IsOrdered (h - δ) (A ++ B) := by
      refine (List.Pairwise.and_mem.1 hord).imp fun {x y} hxy => ?_
      obtain ⟨⟨k, rfl⟩, ⟨k', rfl⟩⟩ := And.intro ((hAB x).1 hxy.1) ((hAB y).1 hxy.2.1)
      rw [hR.place_x (hreachL k), hR.place_x (hreachL k')]
      refine (hδ _ hm _ hm k).1 k' ?_
      have := hxy.2.2
      rwa [hR.place_x (L.reaches_of_crossing k),
        hR.place_x (L.reaches_of_crossing k')] at this
    simp only [Chart.IsOrdered, List.pairwise_append] at hAB' ⊢
    refine ⟨⟨hAB'.1, hTδ, fun x hx' y hy => ?_⟩, hAB'.2.1, fun x hx' y hy => ?_⟩
    · obtain ⟨k, rfl⟩ := (hAB x).1 (List.mem_append_left _ hx')
      obtain ⟨j, rfl⟩ := (hT y).1 hy
      obtain ⟨b, hb⟩ := L.exists_end_below a j
      rw [hR.place_x (hreachL k), hR.place_x (hreachR j)]
      exact ((hδ _ hm _ hm k).2 _ b hb).1
        (hR.place_x (L.reaches_of_crossing k) ▸ hA _ hx')
    · rcases List.mem_append.1 hx' with hx' | hx'
      · exact hAB'.2.2 x hx' y hy
      obtain ⟨k, rfl⟩ := (hAB y).1 (List.mem_append_right _ hy)
      obtain ⟨j, rfl⟩ := (hT x).1 hx'
      obtain ⟨b, hb⟩ := L.exists_end_below a j
      rw [hR.place_x (hreachL k), hR.place_x (hreachR j)]
      exact ((hδ _ hm _ hm k).2 _ b hb).2.1
        (hR.place_x (L.reaches_of_crossing k) ▸ hB _ hy)
  have hF : C.Follows (fun i => strand (σ i)) (Cluster.belowEnd (L.crossingEnd h) _)
      (L.belowPath a (L.eventAt a) δ) p (h - δ) (A ++ T ++ B) :=
    hR.follows hL hD hσ hmem.1 (fun s hs' => reach s ⟨hs'.1, hs'.2.trans hmem.2⟩)
      (fun s hs' => hS.height_ne ⟨hs'.1, by linarith [hs'.2, hS.height_lt, hδ'.1]⟩
        (by intro e; linarith [hs'.2, hδ'.1]))
      (fun i => by
        rcases i with k | j
        exacts [rfl, (hL.segmentEnd_below a j).symm])
      (fun s hs' i => by
        rcases i with k | j
        · rfl
        · simp [belowPath, σ, min_eq_left hs'.2, h])
      (fun x => by
        have e : x ∈ A ++ T ++ B ↔ x ∈ A ++ B ∨ x ∈ T := by
          simp only [List.mem_append]; tauto
        rw [e, hAB, hT]
        simp [σ, Sum.exists])
      hord'.nodup
  have h₁ := (hF.perm hl.symm).wordIsotopic_levelOn (Coupon := Coupon) hmem.1 fun x hx' =>
    (hcont x hx').mono (Icc_subset_Icc_right hmem.2)
  rw [hF.levelEnds_eq ⟨hmem.1, le_rfl⟩ hord'] at h₁
  have hsame : levelEnds (Cluster.belowEnd (L.crossingEnd h) _)
      (L.belowPath a (L.eventAt a) δ p) = L.endsAt p := by
    have e₁ : Cluster.belowEnd (L.crossingEnd h) _ =
        fun i => L.acrossEnd p (belowEquiv hL hS i) :=
      funext fun i => (acrossEnd_belowEquiv hL hS i).symm
    have e₂ : L.belowPath a (L.eventAt a) δ p =
        fun i => L.acrossLevel p (belowEquiv hL hS i) :=
      funext fun i => belowPath_start hL hS hmin i
    rw [e₁, e₂]
    exact levelEnds_comp _ _ (hL.isLevel_acrossLevel fun b =>
      hS.height_ne (left_mem_Icc.2 (hS.lt_height.trans hS.height_lt).le) hS.lt_height.ne b)
  have hγ : Continuous fun s => L.belowPath a (L.eventAt a) δ s := by
    refine continuous_pi fun i => ?_
    rcases i with k | j <;> simp only [belowPath, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have h₂ := Cluster.wordIsotopic_nil_of_x (Coupon := Coupon)
    (e := Cluster.belowEnd (L.crossingEnd h) _) (γ := L.belowPath a (L.eventAt a) δ) (r := h - δ)
    hmem.2 hγ.continuousOn
    (fun s hs' => hcut.isLevel_below s ⟨hmem.1.trans hs'.1, hs'.2⟩)
    (fun s hs' i => by
      rcases i with k | j
      · exact hD.levelPoint_left (reach s ⟨hmem.1.trans hs'.1, hs'.2⟩ (.inl k)) _
      · simp only [Cluster.belowEnd, belowPath, Sum.elim_inr, ← hL.segmentEnd_below a j]
        exact hD.levelPoint_left (reach s ⟨hmem.1.trans hs'.1, hs'.2⟩ (.inr j)) _)
    (fun s hs' i i' hlt => by
      have hm : s ∈ Icc (h - δ) (h + δ) := ⟨hs'.1, by linarith [hs'.2, hδ'.1]⟩
      have hm₀ : h - δ ∈ Icc (h - δ) (h + δ) := ⟨le_rfl, by linarith [hδ'.1]⟩
      have hm₁ : min (h - δ) (L.height a - δ) = h - δ := min_self _
      have hms : min s (L.height a - δ) = h - δ := min_eq_right hs'.1
      rcases i with k | j <;> rcases i' with k' | j' <;>
        simp only [belowPath, Sum.elim_inl, Sum.elim_inr] at hlt ⊢
      · refine (hδ _ hm _ hm k).1 k' (lt_of_not_ge fun hle => ?_)
        rcases hle.eq_or_lt with he | he
        · rw [hx he] at hlt; exact lt_irrefl _ hlt
        · exact hlt.not_gt ((hδ _ hm₀ _ hm₀ k').1 k he)
      · obtain ⟨b, hb⟩ := L.exists_end_below a j'
        rw [hm₁] at hlt
        rw [hms]
        refine ((hδ _ hm _ hm₀ k).2 _ b hb).1 (lt_of_not_ge fun hle => ?_)
        exact hlt.not_gt (((hδ _ hm₀ _ hm₀ k).2 _ b hb).2.1 (hle.lt_of_ne (hc k).symm))
      · obtain ⟨b, hb⟩ := L.exists_end_below a j
        rw [hm₁] at hlt
        rw [hms]
        refine ((hδ _ hm _ hm₀ k').2 _ b hb).2.1 (lt_of_not_ge fun hle => ?_)
        exact hlt.not_gt (((hδ _ hm₀ _ hm₀ k').2 _ b hb).1 (hle.lt_of_ne (hc k')))
      · rw [hms]
        rw [hm₁] at hlt
        exact hlt)
    (fun i i' e => hF.injective (by
      by_contra hne
      have hi : ∀ i, strand (σ i) ∈ A ++ T ++ B := fun i => (hF.range_eq _).2 ⟨i, rfl⟩
      have hnd : ((A ++ T ++ B).map fun x => C.place x (h - δ) 0).Nodup :=
        List.pairwise_map.2 (hord'.imp ne_of_lt)
      exact hne (List.inj_on_of_nodup_map hnd (hi i) (hi i')
        (by simpa [hF.place _ ⟨hmem.1, le_rfl⟩] using e))))
  have hend : levelEnds (Cluster.belowEnd (L.crossingEnd h) _)
      (L.belowPath a (L.eventAt a) δ (h - δ)) = (A ++ T ++ B).map C.strandEnd :=
    hF.levelEnds_eq ⟨hmem.1, le_rfl⟩ hord'
  have hj := (wordIsotopic_levelWord_append (Coupon := Coupon)
    (e := Cluster.belowEnd (L.crossingEnd h) (L.eventAt a).event)
    hmem.1 hmem.2 hγ.continuousOn hcut.isLevel_below).symm
  rw [hsame] at hj h₁
  rw [hend] at h₂
  have hend' := h₂.isPath_right
  simp only [IsPath] at hend'
  rw [← hend'] at hj h₂
  simpa using hj.trans (h₁.append h₂)

/-- The path from a drawn event: that of the strands, in their order at the start. -/
theorem IsRead.eventually_above {T : List (Fin C.size)}
    (hT : ∀ x, x ∈ T ↔ ∃ j, strand ((L.eventAt a).above j) = x)
    (hTord : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.IsOrdered (L.height a + δ) T) (hq : q < 1)
    {l : List (Fin C.size)}
    (hl : l.Perm (A ++ T ++ B))
    (hcont : ∀ x ∈ l, ContinuousOn (C.place x) (Icc (L.height a) q)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), WordIsotopic (Coupon := Coupon)
      ((A ++ T ++ B).map C.strandEnd) (L.endsAt q)
      (levelWord (Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event)
        (L.abovePath a (L.eventAt a) δ) (L.height a) q)
      (levelWord (C.endOn l) (C.levelOn l) (L.height a + δ) q) := by
  obtain ⟨δ₀, hδ₀, hcut⟩ := hL.exists_isSlabSize hS
  filter_upwards [eventually_sides hs hc, Ioc_mem_nhdsGT hδ₀, hTord] with δ hδ hδ' hTδ
  have hcut := hcut δ hδ'
  have hmin := hcut.lt_above
  set h := L.height a
  set σ : L.Crossing h ⊕ Fin (L.eventAt a).event.tgt.length → Fin S.numSegments :=
    Sum.elim Subtype.val (L.eventAt a).above
  have hσ : Function.Injective σ := fun i j e =>
    (aboveEquiv hL hS hq).injective (Subtype.ext (by simpa [coe_aboveEquiv] using e))
  have hmem : h + δ ∈ Icc h q := ⟨by linarith [hδ'.1], by linarith⟩
  have reach : ∀ s ∈ Icc h q, ∀ i, L.Reaches (σ i) s := fun s hs' i => by
    rcases i with k | j
    · exact hS.reaches_crossing k ⟨hS.lt_height.le.trans hs'.1, hs'.2⟩
    · exact hS.reaches_above hL j hs'
  have hreachL : ∀ k : L.Crossing h, L.Reaches k.1 (h + δ) := fun k => reach _ hmem (.inl k)
  have hreachR : ∀ j, L.Reaches ((L.eventAt a).above j) (h + δ) := fun j => reach _ hmem (.inr j)
  have hord' : C.IsOrdered (h + δ) (A ++ T ++ B) := by
    have hm : h + δ ∈ Icc (h - δ) (h + δ) := ⟨by linarith [hδ'.1], le_rfl⟩
    have hAB' : C.IsOrdered (h + δ) (A ++ B) := by
      refine (List.Pairwise.and_mem.1 hord).imp fun {x y} hxy => ?_
      obtain ⟨⟨k, rfl⟩, ⟨k', rfl⟩⟩ := And.intro ((hAB x).1 hxy.1) ((hAB y).1 hxy.2.1)
      rw [hR.place_x (hreachL k), hR.place_x (hreachL k')]
      refine (hδ _ hm _ hm k).1 k' ?_
      have := hxy.2.2
      rwa [hR.place_x (L.reaches_of_crossing k),
        hR.place_x (L.reaches_of_crossing k')] at this
    simp only [Chart.IsOrdered, List.pairwise_append] at hAB' ⊢
    refine ⟨⟨hAB'.1, hTδ, fun x hx' y hy => ?_⟩, hAB'.2.1, fun x hx' y hy => ?_⟩
    · obtain ⟨k, rfl⟩ := (hAB x).1 (List.mem_append_left _ hx')
      obtain ⟨j, rfl⟩ := (hT y).1 hy
      obtain ⟨b, hb⟩ := L.exists_end_above a j
      rw [hR.place_x (hreachL k), hR.place_x (hreachR j)]
      exact ((hδ _ hm _ hm k).2 _ b hb).1
        (hR.place_x (L.reaches_of_crossing k) ▸ hA _ hx')
    · rcases List.mem_append.1 hx' with hx' | hx'
      · exact hAB'.2.2 x hx' y hy
      obtain ⟨k, rfl⟩ := (hAB y).1 (List.mem_append_right _ hy)
      obtain ⟨j, rfl⟩ := (hT x).1 hx'
      obtain ⟨b, hb⟩ := L.exists_end_above a j
      rw [hR.place_x (hreachL k), hR.place_x (hreachR j)]
      exact ((hδ _ hm _ hm k).2 _ b hb).2.1
        (hR.place_x (L.reaches_of_crossing k) ▸ hB _ hy)
  have hF : C.Follows (fun i => strand (σ i)) (Cluster.aboveEnd (L.crossingEnd h) _)
      (L.abovePath a (L.eventAt a) δ) (h + δ) q (A ++ T ++ B) :=
    hR.follows hL hD hσ hmem.2 (fun s hs' => reach s ⟨hmem.1.trans hs'.1, hs'.2⟩)
      (fun s hs' => hS.height_ne ⟨by linarith [hs'.1, hS.lt_height, hδ'.1], hs'.2⟩
        (by intro e; linarith [hs'.1, hδ'.1]))
      (fun i => by
        rcases i with k | j
        exacts [rfl, (hL.segmentEnd_above a j).symm])
      (fun s hs' i => by
        rcases i with k | j
        · rfl
        · simp [abovePath, σ, max_eq_left hs'.1, h])
      (fun x => by
        have e : x ∈ A ++ T ++ B ↔ x ∈ A ++ B ∨ x ∈ T := by
          simp only [List.mem_append]; tauto
        rw [e, hAB, hT]
        simp [σ, Sum.exists])
      hord'.nodup
  have h₁ := (hF.perm hl.symm).wordIsotopic_levelOn (Coupon := Coupon) hmem.2 fun x hx' =>
    (hcont x hx').mono (Icc_subset_Icc_left hmem.1)
  rw [hF.levelEnds_eq ⟨le_rfl, hmem.2⟩ hord'] at h₁
  have hsame : levelEnds (Cluster.aboveEnd (L.crossingEnd h) _)
      (L.abovePath a (L.eventAt a) δ q) = L.endsAt q := by
    have e₁ : Cluster.aboveEnd (L.crossingEnd h) _ =
        fun i => L.acrossEnd q (aboveEquiv hL hS hq i) :=
      funext fun i => (acrossEnd_aboveEquiv hL hS hq i).symm
    have e₂ : L.abovePath a (L.eventAt a) δ q =
        fun i => L.acrossLevel q (aboveEquiv hL hS hq i) :=
      funext fun i => abovePath_end hL hS hq hmin i
    rw [e₁, e₂]
    exact levelEnds_comp _ _ (hL.isLevel_acrossLevel fun b =>
      hS.height_ne (right_mem_Icc.2 (hS.lt_height.trans hS.height_lt).le) hS.height_lt.ne' b)
  have hγ : Continuous fun s => L.abovePath a (L.eventAt a) δ s := by
    refine continuous_pi fun i => ?_
    rcases i with k | j <;> simp only [abovePath, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have h₂ := Cluster.wordIsotopic_nil_of_x (Coupon := Coupon)
    (e := Cluster.aboveEnd (L.crossingEnd h) _) (γ := L.abovePath a (L.eventAt a) δ) (r := h + δ)
    hmem.1 hγ.continuousOn
    (fun s hs' => hcut.isLevel_above s ⟨hs'.1, hs'.2.trans hmem.2⟩)
    (fun s hs' i => by
      rcases i with k | j
      · exact hD.levelPoint_left (reach s ⟨hs'.1, hs'.2.trans hmem.2⟩ (.inl k)) _
      · simp only [Cluster.aboveEnd, abovePath, Sum.elim_inr, ← hL.segmentEnd_above a j]
        exact hD.levelPoint_left (reach s ⟨hs'.1, hs'.2.trans hmem.2⟩ (.inr j)) _)
    (fun s hs' i i' hlt => by
      have hm : s ∈ Icc (h - δ) (h + δ) := ⟨by linarith [hs'.1, hδ'.1], hs'.2⟩
      have hm₀ : h + δ ∈ Icc (h - δ) (h + δ) := ⟨by linarith [hδ'.1], le_rfl⟩
      have hm₁ : max (h + δ) (L.height a + δ) = h + δ := max_self _
      have hms : max s (L.height a + δ) = h + δ := max_eq_right hs'.2
      rcases i with k | j <;> rcases i' with k' | j' <;>
        simp only [abovePath, Sum.elim_inl, Sum.elim_inr] at hlt ⊢
      · refine (hδ _ hm _ hm k).1 k' (lt_of_not_ge fun hle => ?_)
        rcases hle.eq_or_lt with he | he
        · rw [hx he] at hlt; exact lt_irrefl _ hlt
        · exact hlt.not_gt ((hδ _ hm₀ _ hm₀ k').1 k he)
      · obtain ⟨b, hb⟩ := L.exists_end_above a j'
        rw [hm₁] at hlt
        rw [hms]
        refine ((hδ _ hm _ hm₀ k).2 _ b hb).1 (lt_of_not_ge fun hle => ?_)
        exact hlt.not_gt (((hδ _ hm₀ _ hm₀ k).2 _ b hb).2.1 (hle.lt_of_ne (hc k).symm))
      · obtain ⟨b, hb⟩ := L.exists_end_above a j
        rw [hm₁] at hlt
        rw [hms]
        refine ((hδ _ hm _ hm₀ k').2 _ b hb).2.1 (lt_of_not_ge fun hle => ?_)
        exact hlt.not_gt (((hδ _ hm₀ _ hm₀ k').2 _ b hb).1 (hle.lt_of_ne (hc k')))
      · rw [hms]
        rw [hm₁] at hlt
        exact hlt)
    (fun i i' e => hF.injective (by
      by_contra hne
      have hi : ∀ i, strand (σ i) ∈ A ++ T ++ B := fun i => (hF.range_eq _).2 ⟨i, rfl⟩
      have hnd : ((A ++ T ++ B).map fun x => C.place x (h + δ) 0).Nodup :=
        List.pairwise_map.2 (hord'.imp ne_of_lt)
      exact hne (List.inj_on_of_nodup_map hnd (hi i) (hi i')
        (by simpa [hF.place _ ⟨le_rfl, hmem.2⟩] using e))))
  have hend : levelEnds (Cluster.aboveEnd (L.crossingEnd h) _)
      (L.abovePath a (L.eventAt a) δ (h + δ)) = (A ++ T ++ B).map C.strandEnd :=
    hF.levelEnds_eq ⟨le_rfl, hmem.2⟩ hord'
  have hj := (wordIsotopic_levelWord_append (Coupon := Coupon)
    (e := Cluster.aboveEnd (L.crossingEnd h) (L.eventAt a).event)
    hmem.1 hmem.2 hγ.continuousOn hcut.isLevel_above).symm
  rw [hsame] at hj h₁
  rw [hend] at h₂
  have hend' := h₂.isPath_right
  simp only [IsPath] at hend'
  rw [hend'] at hj h₂
  simpa using hj.trans (h₂.append h₁)

end Layout

end Canon.Skein.RibbonLevel

end
