import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CutFamily

/-!
# Slabs of layouts that agree there

The word of a slab depends only on the segments that reach it, with their framings, when all the
nodes keep their heights.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.wordIsotopic_slabWord_congr`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L L' : Layout S}

/-- With the same heights of all nodes the slopes have the same signs. -/
theorem dir_one_congr (hn : ∀ n, L'.pos n 1 = L.pos n 1) (k : Fin S.numSegments) :
    L'.dir k 1 = L.dir k 1 := by rw [dir_apply_one, dir_apply_one, hn, hn]

/-- With the same heights of all nodes the events are the same. -/
theorem eventAt_congr (hn : ∀ n, L'.pos n 1 = L.pos n 1) (a : S.EventNode) :
    L'.eventAt a = L.eventAt a := by
  rcases a with v | c
  · simp only [eventAt, dir_one_congr hn]
  · rfl

/-- A segment with the same nodes and framings has the same levels. -/
theorem levelPoint_congr {k : Fin S.numSegments}
    (h : ∀ b, L'.pos (S.node k b) = L.pos (S.node k b) ∧ L'.frame k b = L.frame k b) (s t : ℝ) :
    L'.levelPoint k s t = L.levelPoint k s t := by
  simp only [levelPoint, point, paramAt, frameAt, dir, (h false).1, (h true).1, (h false).2,
    (h true).2]

/-- Layouts that agree on the segments reaching a slab have the same ends and word there. -/
theorem IsAdmissible.wordIsotopic_slabWord_congr (hL : L.IsAdmissible) (hL' : L'.IsAdmissible)
    (hn : ∀ n, L'.pos n 1 = L.pos n 1) {a : S.EventNode} {p q : ℝ} (hS : L.IsSlab a p q)
    (hq : q < 1) (centre : L'.pos (Shape.eventNode a) = L.pos (Shape.eventNode a))
    (same : ∀ k, L.pos (L.lowNode k) 1 ≤ q → p ≤ L.pos (L.highNode k) 1 → ∀ b,
      L'.pos (S.node k b) = L.pos (S.node k b) ∧ L'.frame k b = L.frame k b) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a) (L'.slabWord p q a) ∧
      L'.endsAt p = L.endsAt p ∧ L'.endsAt q = L.endsAt q := by
  have hh : ∀ b, L'.height b = L.height b := fun b => by rw [height_eq, height_eq, hn]
  have hE := eventAt_congr hn a
  have hlow : ∀ k, L'.lowNode k = L.lowNode k := fun k => by
    simp only [lowNode, dir_one_congr hn]
  have hhigh : ∀ k, L'.highNode k = L.highNode k := fun k => by
    simp only [highNode, dir_one_congr hn]
  have hS' : L'.IsSlab a p q := ⟨hS.neg_one_le, hS.le_one, by rw [hh]; exact hS.lt_height,
    by rw [hh]; exact hS.height_lt, fun b hb => hS.eq_of_mem b (by rw [← hh]; exact hb)⟩
  -- the levels above the two ends
  have ends : ∀ c ∈ Icc p q, (∀ b, L.height b ≠ c) → L'.endsAt c = L.endsAt c := by
    intro c hc free
    have iff : ∀ k, (L.pos (L.lowNode k) 1 ≤ c ∧ c < L.pos (L.highNode k) 1) ↔
        (L'.pos (L'.lowNode k) 1 ≤ c ∧ c < L'.pos (L'.highNode k) 1) := fun k => by
      rw [hlow, hhigh, hn, hn]
    rw [endsAt, endsAt, ← levelEnds_comp (L'.acrossEnd c) (Equiv.subtypeEquivRight iff)
      (hL'.isLevel_acrossLevel fun b => by rw [hh]; exact free b)]
    congr 1
    · funext k
      simp [acrossEnd, segmentEnd, dir_one_congr hn]
    · funext k
      exact levelPoint_congr (same k.1 (k.2.1.trans hc.2) (hc.1.trans k.2.2.le)) c c
  have pq : p ≤ q := hS.lt_height.le.trans hS.height_lt.le
  refine ⟨?_, ends p (left_mem_Icc.2 pq) (hS.height_ne (left_mem_Icc.2 pq) hS.lt_height.ne),
    ends q (right_mem_Icc.2 pq) (hS.height_ne (right_mem_Icc.2 pq) hS.height_lt.ne')⟩
  obtain ⟨δ₁, hδ₁⟩ := hL.exists_isSlabSize hS
  obtain ⟨δ₂, hδ₂⟩ := hL'.exists_isSlabSize hS'
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁.1 hδ₂.1
  have size₁ : L.IsSlabSize a (L.eventAt a) p q δ :=
    ⟨hδ, fun d hd => hδ₁.2 d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩⟩
  have size₂ : L'.IsSlabSize a (L'.eventAt a) p q δ :=
    ⟨hδ, fun d hd => hδ₂.2 d ⟨hd.1, hd.2.trans (min_le_right _ _)⟩⟩
  have k₁ := hL.wordIsotopic_slabWord hS hq size₁
  have k₂ := hL'.wordIsotopic_slabWord hS' hq size₂
  rw [ends p (left_mem_Icc.2 pq) (hS.height_ne (left_mem_Icc.2 pq) hS.lt_height.ne),
    ends q (right_mem_Icc.2 pq) (hS.height_ne (right_mem_Icc.2 pq) hS.height_lt.ne')] at k₂
  rw [hE] at k₂
  have c₁ := size₁.2 δ ⟨hδ, le_rfl⟩
  have c₂ := size₂.2 δ ⟨hδ, le_rfl⟩
  rw [hE] at c₂
  have sloped := hS.isSloped hL
  have db : ∀ j, L.dir ((L.eventAt a).below j) 1 ≠ 0 := fun j =>
    (L.exists_end_below a j).elim fun b hb => sloped _ b hb
  have da : ∀ j, L.dir ((L.eventAt a).above j) 1 ≠ 0 := fun j =>
    (L.exists_end_above a j).elim fun b hb => sloped _ b hb
  have cross : ∀ k, ((L.pos (S.node k false) 1 - L.height a) *
      (L.pos (S.node k true) 1 - L.height a) < 0) ↔ ((L'.pos (S.node k false) 1 - L'.height a) *
        (L'.pos (S.node k true) 1 - L'.height a) < 0) := fun k => by rw [hh, hn, hn]
  let σ : L.Crossing (L.height a) ≃ L'.Crossing (L'.height a) := Equiv.subtypeEquivRight cross
  have r₁ := c₁.wordIsotopic_renamed db da (Equiv.refl _)
  have r₂ := c₂.wordIsotopic_renamed (fun j => by rw [dir_one_congr hn]; exact db j)
    (fun j => by rw [dir_one_congr hn]; exact da j) σ
  have crossSame : ∀ k : L.Crossing (L.height a), ∀ b,
      L'.pos (S.node k.1 b) = L.pos (S.node k.1 b) ∧ L'.frame k.1 b = L.frame k.1 b := fun k =>
    same k.1 ((hS.crossing_bounds k).1.trans pq) (pq.trans (hS.crossing_bounds k).2)
  have belowSame : ∀ j b, L'.pos (S.node ((L.eventAt a).below j) b) =
      L.pos (S.node ((L.eventAt a).below j) b) ∧
        L'.frame ((L.eventAt a).below j) b = L.frame ((L.eventAt a).below j) b := fun j =>
    same _ ((((L.reaches_iff (db j)).1 (hS.reaches_below hL j
      (left_mem_Icc.2 hS.lt_height.le))).1).trans pq) ((L.reaches_iff (db j)).1
        (hS.reaches_below hL j (left_mem_Icc.2 hS.lt_height.le))).2
  have aboveSame : ∀ j b, L'.pos (S.node ((L.eventAt a).above j) b) =
      L.pos (S.node ((L.eventAt a).above j) b) ∧
        L'.frame ((L.eventAt a).above j) b = L.frame ((L.eventAt a).above j) b := fun j =>
    same _ ((L.reaches_iff (da j)).1 (hS.reaches_above hL j (right_mem_Icc.2 hS.height_lt.le))).1
      (pq.trans ((L.reaches_iff (da j)).1
        (hS.reaches_above hL j (right_mem_Icc.2 hS.height_lt.le))).2)
  have eb : ∀ d s i, L'.belowPath a (L.eventAt a) d s (Equiv.sumCongr σ (Equiv.refl _) i) =
      L.belowPath a (L.eventAt a) d s i := fun d s i => by
    rcases i with k | j
    · exact levelPoint_congr (crossSame k) s s
    · simp only [belowPath, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, Sum.elim_inr, hh]
      exact levelPoint_congr (belowSame j) _ s
  have ea : ∀ d s i, L'.abovePath a (L.eventAt a) d s (Equiv.sumCongr σ (Equiv.refl _) i) =
      L.abovePath a (L.eventAt a) d s i := fun d s i => by
    rcases i with k | j
    · exact levelPoint_congr (crossSame k) s s
    · simp only [abovePath, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inr, Sum.elim_inr, hh]
      exact levelPoint_congr (aboveSame j) _ s
  have ee : (fun k => L'.crossingEnd (L'.height a) (σ k)) = L.crossingEnd (L.height a) := by
    funext k
    simp [crossingEnd, segmentEnd, σ, dir_one_congr hn]
  have ec : (L'.clusterAt a (L.eventAt a) δ).relabel σ =
      (L.clusterAt a (L.eventAt a) δ).relabel (Equiv.refl _) := by
    simp only [Cluster.relabel, clusterAt, Cluster.others, levelAt, hh, centre,
      fun j s t => levelPoint_congr (belowSame j) s t,
      fun j s t => levelPoint_congr (aboveSame j) s t,
      Prod.mk.injEq, and_true]
    funext k
    exact levelPoint_congr (crossSame k) _ _
  simp only [eb, ea, ee, ec, hh, Equiv.sumCongr_refl, Equiv.refl_apply, zero_mul, add_zero,
    one_mul, add_sub_cancel] at r₁ r₂
  refine k₁.trans (((r₁.symm.trans r₂).cast ?_ ?_).trans k₂.symm)
  · rw [endsAt, ← levelEnds_comp _ (belowEquiv hL hS) (hL.isLevel_acrossLevel
      (hS.height_ne (left_mem_Icc.2 pq) hS.lt_height.ne)), funext (acrossEnd_belowEquiv hL hS),
      ← funext (belowPath_start hL hS c₁.lt_below)]
  · rw [endsAt, ← levelEnds_comp _ (aboveEquiv hL hS hq) (hL.isLevel_acrossLevel
      (hS.height_ne (right_mem_Icc.2 pq) hS.height_lt.ne')), funext (acrossEnd_aboveEquiv hL hS hq),
      ← funext (abovePath_end hL hS hq c₁.lt_above)]

end Layout

end Canon.Skein.RibbonLevel

end
