import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterFlip
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSlabWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSlice
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSliceEvents

/-!
# The slabs of cups, caps and coupons

In a slab round the event of a slice with a cup, a cap or a coupon the word of the layout is the
slice.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.wordIsotopic_slabWord_cup`,
  `Canon.Skein.RibbonLevel.Layout.IsRead.wordIsotopic_slabWord_cap`,
  `Canon.Skein.RibbonLevel.Layout.IsRead.wordIsotopic_slabWord_coupon`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {ι : Type*} [Fintype ι] {e : ι → TangleEnd κ} {g : Event κ Coupon} {D : Cluster g ι}
  {x : TangleEnd κ}

/-- A drawn minimum of any event equal to one, with the first leg on the right. -/
private theorem exists_isWord_minimum_flip' (hg : g = .minimum x) (hD : D.IsDrawn e)
    {j₀ j₁ : Fin g.tgt.length} (h₀ : j₀.1 = 0) (h₁ : j₁.1 = 1)
    (h : (D.above j₁).1.1 < (D.above j₀).1.1) :
    ∃ w, D.IsWord e w ∧ WordIsotopic (levelEnds (Cluster.belowEnd e g) D.belowLevel)
      (levelEnds (Cluster.aboveEnd e g) D.aboveLevel) w
      [⟨D.leftEnds e, .cup x.flip, D.rightEnds e⟩] := by
  subst hg
  obtain rfl : j₀ = ⟨0, Nat.two_pos⟩ := Fin.ext h₀
  obtain rfl : j₁ = ⟨1, Nat.one_lt_two⟩ := Fin.ext h₁
  exact hD.exists_isWord_minimum_flip h

/-- A drawn maximum of any event equal to one, with the first leg on the right. -/
private theorem exists_isWord_maximum_flip' (hg : g = .maximum x) (hD : D.IsDrawn e)
    {j₀ j₁ : Fin g.src.length} (h₀ : j₀.1 = 0) (h₁ : j₁.1 = 1)
    (h : (D.below j₁).1.1 < (D.below j₀).1.1) :
    ∃ w, D.IsWord e w ∧ WordIsotopic (levelEnds (Cluster.belowEnd e g) D.belowLevel)
      (levelEnds (Cluster.aboveEnd e g) D.aboveLevel) w
      [⟨D.leftEnds e, .cap x.flip, D.rightEnds e⟩] := by
  subst hg
  obtain rfl : j₀ = ⟨0, Nat.two_pos⟩ := Fin.ext h₀
  obtain rfl : j₁ = ⟨1, Nat.one_lt_two⟩ := Fin.ext h₁
  exact hD.exists_isWord_maximum_flip h

end Layout

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}
  (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes) (hD : L.IsFramedLeft)
  (hreg : L.IsRegular) (hlt : ∀ i, C.lo i < C.hi i) (hG : C.IsGraphs)
  (hgp : ∀ a x, (L.eventAt a).event = .pass x → C.IsApart (L.height a))
  {a : S.EventNode} {p q : ℝ} (hS : L.IsSlab a p q) (hq : q < 1) {A B : List (Fin C.size)}
  (hsp : C.IsSpanning p q (A ++ B)) (hord : ∀ t ∈ Icc p q, C.IsOrdered t (A ++ B))
include hR hL hs hD hreg hlt hG hgp hS hq hsp hord

omit hD hG hgp hS hq hord in
/-- The strands through the height of an event are those beside it, if all others there are at
its point. -/
theorem IsRead.crossing_iff_of_sides {h : ℝ} (hh : h = L.height a) (hm : h ∈ Ioo p q)
    (hA : ∀ y ∈ A, C.place y h 0 < L.pos (Shape.eventNode a) 0)
    (hB : ∀ y ∈ B, L.pos (Shape.eventNode a) 0 < C.place y h 0)
    (hrest : ∀ y, h ∈ Icc (C.lo y) (C.hi y) →
      y ∈ A ++ B ∨ C.place y h = L.pos (Shape.eventNode a)) (y : Fin C.size) :
    y ∈ A ++ B ↔ ∃ k : L.Crossing (L.height a), strand k.1 = y := by
  subst hh
  rw [hR.crossing_strand_iff hL hs hreg hlt]
  refine ⟨fun hy => ⟨⟨(hsp y hy).1.trans hm.1.le, hm.2.le.trans (hsp y hy).2⟩, fun e => ?_⟩,
    fun ⟨hy, hne⟩ => (hrest y hy).resolve_right hne⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact (hA y hy).ne (by rw [e])
  · exact (hB y hy).ne' (by rw [e])

/-- The slab round the bottom of a cup gives the cup. -/
theorem IsRead.wordIsotopic_slabWord_cup {x : TangleEnd κ}
    (h : C.IsGenerator L.coupon S.label p q A B (.cup x)) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a)
      [⟨A.map C.strandEnd, .cup x, B.map C.strandEnd⟩] := by
  obtain ⟨i, j, m, hm, hix, hjx, hi, hj, hi', hj', hl, hnc, hij, ho, hlt'⟩ := h
  have hne : i ≠ j := fun e => by
    have hn := hl.1
    simp [e, List.nodup_append] at hn
  have hm1 : m ∈ Ioo (-1 : ℝ) 1 :=
    ⟨hS.neg_one_le.trans_lt hm.1, hm.2.trans_le hS.le_one⟩
  obtain ⟨b, hb, hpos⟩ := hR.exists_node_at_end hs (hlt i) (.inl hi.symm) hm1
  obtain rfl : b = a := hS.eq_of_mem b (hb.symm ▸ ⟨hm.1.le, hm.2.le⟩)
  subst hb
  set h := L.height b
  obtain ⟨x', hg⟩ : ∃ x', (L.eventAt b).event = .minimum x' := by
    rcases L.event_cases b with ⟨y, hy⟩ | hy | ⟨y, hy⟩ | ⟨c, rfl⟩
    · exact absurd (hgp b y hy i j ⟨hi.le, hm.2.le.trans hi'⟩ ⟨hj.le, hm.2.le.trans hj'⟩
        (by rw [hij])) hne
    · exact hy
    · obtain ⟨k, hk⟩ := hR.exists_hi_of_maximum hL hs hreg hy
      have hkl := hl.2 k ((hlt k).le.trans (hk ▸ hm.2.le)) (hk ▸ hm.1.le)
      simp only [List.mem_append, List.mem_cons] at hkl
      rcases hkl with hkl | rfl | rfl | hkl
      · exact absurd hk (ne_end_of_spanning hsp (List.mem_append_left _ hkl) hm).2
      · exact absurd hk (hm.2.trans_le hi').ne'
      · exact absurd hk (hm.2.trans_le hj').ne'
      · exact absurd hk (ne_end_of_spanning hsp (List.mem_append_right _ hkl) hm).2
    · exact absurd ⟨hm.1.le, hm.2.le⟩ (hnc c)
  have hsides := (ho h ⟨le_rfl, hm.2.le⟩).1
  have hA : ∀ y ∈ A, C.place y h 0 < L.pos (Shape.eventNode b) 0 := fun y hy => by
    rw [hpos]
    exact (List.pairwise_append.1 hsides).2.2 y hy i List.mem_cons_self
  have hB : ∀ y ∈ B, L.pos (Shape.eventNode b) 0 < C.place y h 0 := fun y hy => by
    rw [hpos]
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hsides).2.1).1 y hy
  have hAB := hR.crossing_iff_of_sides hL hs hreg hlt hsp rfl hm hA hB fun y hy => by
    have hk := hl.2 y (hy.1.trans hm.2.le) (hm.1.le.trans hy.2)
    simp only [List.mem_append, List.mem_cons] at hk ⊢
    rcases hk with hk | rfl | rfl | hk
    exacts [.inl (.inl hk), .inr hpos.symm, .inr (hij.symm.trans hpos.symm), .inl (.inr hk)]
  have h2 : (L.eventAt b).event.tgt.length = 2 := by rw [hg]; rfl
  have h0 : (L.eventAt b).event.src.length = 0 := by rw [hg]; rfl
  let j₀ : Fin (L.eventAt b).event.tgt.length := ⟨0, by omega⟩
  let j₁ : Fin (L.eventAt b).event.tgt.length := ⟨1, by omega⟩
  have hmem : ∀ k, strand ((L.eventAt b).above k) = i ∨ strand ((L.eventAt b).above k) = j := by
    intro k
    have e := hR.lo_eq hL hs hreg k fun k' => absurd k'.2 (by omega)
    have hkl := hl.2 (strand ((L.eventAt b).above k)) (e.le.trans hm.2.le)
      (hm.1.le.trans (e.symm.le.trans (hlt _).le))
    simp only [List.mem_append, List.mem_cons] at hkl
    rcases hkl with hkl | hkl | hkl | hkl
    · exact absurd e (ne_end_of_spanning hsp (List.mem_append_left _ hkl) hm).1
    · exact .inl hkl
    · exact .inr hkl
    · exact absurd e (ne_end_of_spanning hsp (List.mem_append_right _ hkl) hm).1
  have hdiff : strand ((L.eventAt b).above j₀) ≠ strand ((L.eventAt b).above j₁) := fun e =>
    absurd (congrArg Fin.val (hR.strand_above_injective hL hS e)) (by simp [j₀, j₁])
  have hx' : C.strandEnd (strand ((L.eventAt b).above j₀)) = x' := by
    have key : ∀ (g : Event κ Coupon), g = .minimum x' → ∀ k : Fin g.tgt.length, k.1 = 0 →
        g.tgt.get k = x' := by
      rintro _ rfl k hk
      obtain rfl : k = ⟨0, Nat.two_pos⟩ := Fin.ext hk
      rfl
    rw [hR.strandEnd, hL.segmentEnd_above]
    exact key _ hg j₀ rfl
  have hall : ∀ y, y ∈ [i, j] ↔ ∃ k, strand ((L.eventAt b).above k) = y := by
    intro y
    refine ⟨fun hy => ?_, fun ⟨k, hk⟩ => hk ▸ by simpa using hmem k⟩
    rcases hmem j₀ with e₀ | e₀ <;> rcases hmem j₁ with e₁ | e₁ <;>
      first | exact absurd (e₀.trans e₁.symm) hdiff | skip
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> first | exact ⟨j₀, e₀⟩ | exact ⟨j₁, e₁⟩
  have hspan : C.IsSpanning p h (A ++ [] ++ B) := fun y hy => by
    simp only [List.append_nil] at hy
    exact ⟨(hsp y hy).1, hm.2.le.trans (hsp y hy).2⟩
  have hspan' : C.IsSpanning h q (A ++ [i, j] ++ B) := fun y hy => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (hy | rfl | rfl) | hy
    exacts [⟨(hsp y (List.mem_append_left _ hy)).1.trans hm.1.le,
        (hsp y (List.mem_append_left _ hy)).2⟩, ⟨hi.le, hi'⟩, ⟨hj.le, hj'⟩,
      ⟨(hsp y (List.mem_append_right _ hy)).1.trans hm.1.le,
        (hsp y (List.mem_append_right _ hy)).2⟩]
  have hlist : ∀ y, C.lo y ≤ p → p < C.hi y → y ∈ A ++ [] ++ B := fun y h₁ h₂ => by
    have hk := hl.2 y (h₁.trans (hm.1.trans hm.2).le) h₂.le
    simp only [List.mem_append, List.mem_cons, List.append_nil] at hk ⊢
    rcases hk with hk | rfl | rfl | hk
    exacts [.inl hk, absurd (hi ▸ h₁) hm.1.not_ge, absurd (hj ▸ h₁) hm.1.not_ge, .inr hk]
  have hlist' : ∀ y, C.lo y ≤ q → q < C.hi y → y ∈ A ++ [i, j] ++ B := fun y h₁ h₂ => by
    simpa using hl.2 y h₁ ((hm.1.trans hm.2).le.trans h₂.le)
  have hord' : ∀ t ∈ Ioc h q, C.IsOrdered t (A ++ [i, j] ++ B) := fun t ht => by
    simpa using (ho t ⟨ht.1.le, ht.2⟩).1.insert_pair (ho t ⟨ht.1.le, ht.2⟩).2 (hlt' t ht)
  have hord₀ : ∀ t ∈ Ico p h, C.IsOrdered t (A ++ [] ++ B) := fun t ht => by
    simpa using hord t ⟨ht.1, ht.2.le.trans hm.2.le⟩
  refine hR.wordIsotopic_slabWord_event hL hs hD hlt hG hS hq hAB (hord h ⟨hm.1.le, hm.2.le⟩) hA hB
    (fun y => by simp [Fin.forall_iff, h0]) hall hspan hspan' hlist hlist' hord₀ hord'
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hix, hjx]) ?_
  have hsrc : (List.ofFn fun k => strand ((L.eventAt b).below k)) = [] := by simp [h0]
  rcases hmem j₀ with e₀ | e₀
  · have e₁ : strand ((L.eventAt b).above j₁) = j :=
      (hmem j₁).resolve_left fun e => hdiff (e₀.trans e.symm)
    obtain rfl : x' = x := hx'.symm.trans (e₀ ▸ hix)
    have htgt : (List.ofFn fun k => strand ((L.eventAt b).above k)) = [i, j] := by
      refine List.ext_getElem (by simp [h2]) fun k hk hk' => ?_
      rcases k with _ | _ | k
      · simpa [j₀] using e₀
      · simpa [j₁] using e₁
      · simp at hk'
    have hslice : (L.eventAt b).event.drawnWord.map
        (Slice.whisker · (A.map C.strandEnd) (B.map C.strandEnd)) =
          [⟨A.map C.strandEnd, .cup x', B.map C.strandEnd⟩] := by
      rw [congrArg Event.drawnWord hg]
      simp [Event.drawnWord, Slice.whisker]
    rw [← hslice]
    refine hR.eventually_orderedCluster hL hS hAB (hord h ⟨hm.1.le, hm.2.le⟩) hA hB
      (.of_forall fun _ => by rw [hsrc]; exact List.Pairwise.nil) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.2)] with δ hδ
    rw [htgt]
    exact (List.pairwise_append.1 (List.pairwise_append.1
      (hord' (h + δ) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)).1).2.1
  · have e₁ : strand ((L.eventAt b).above j₁) = i :=
      (hmem j₁).resolve_right fun e => hdiff (e₀.trans e.symm)
    obtain rfl : x = x'.flip := by rw [← hx', e₀, hjx, TangleEnd.flip_flip]
    have hone := hord h ⟨hm.1.le, hm.2.le⟩
    have hc := hR.injective_others hL hS hAB hone
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.2), Ioo_mem_nhdsGT (sub_pos.2 hS.height_lt)]
      with δ hδ hδ' hdr
    obtain ⟨el, er⟩ := hR.ends_clusterAt hc hAB hone hA hB δ
    rw [← el, ← er]
    refine exists_isWord_minimum_flip' hg hdr (j₀ := j₀) (j₁ := j₁) rfl rfl ?_
    have hlt₂ := hlt' (h + δ) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    rw [← e₁, ← e₀, hR.place_x (hS.reaches_above hL j₁ ⟨by linarith [hδ'.1], by linarith [hδ'.2]⟩),
      hR.place_x (hS.reaches_above hL j₀ ⟨by linarith [hδ'.1], by linarith [hδ'.2]⟩)] at hlt₂
    exact sub_lt_sub_right hlt₂ _

/-- The slab round the top of a cap gives the cap. -/
theorem IsRead.wordIsotopic_slabWord_cap {x : TangleEnd κ}
    (h : C.IsGenerator L.coupon S.label p q A B (.cap x)) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a)
      [⟨A.map C.strandEnd, .cap x, B.map C.strandEnd⟩] := by
  obtain ⟨i, j, m, hm, hix, hjx, hi, hj, hi', hj', hl, hnc, hij, ho, hlt'⟩ := h
  have hne : i ≠ j := fun e => by
    have hn := hl.1
    simp [e, List.nodup_append] at hn
  have hm1 : m ∈ Ioo (-1 : ℝ) 1 :=
    ⟨hS.neg_one_le.trans_lt hm.1, hm.2.trans_le hS.le_one⟩
  obtain ⟨b, hb, hpos⟩ := hR.exists_node_at_end hs (hlt i) (.inr hi.symm) hm1
  obtain rfl : b = a := hS.eq_of_mem b (hb.symm ▸ ⟨hm.1.le, hm.2.le⟩)
  subst hb
  set h := L.height b
  obtain ⟨x', hg⟩ : ∃ x', (L.eventAt b).event = .maximum x' := by
    rcases L.event_cases b with ⟨y, hy⟩ | ⟨y, hy⟩ | hy | ⟨c, rfl⟩
    · exact absurd (hgp b y hy i j ⟨hi'.trans hm.1.le, hi.ge⟩ ⟨hj'.trans hm.1.le, hj.ge⟩
        (by rw [hij])) hne
    · obtain ⟨k, hk⟩ := hR.exists_lo_of_minimum hL hs hreg hy
      have hkl := hl.2 k (hk ▸ hm.2.le) ((hm.1.le.trans hk.ge).trans (hlt k).le)
      simp only [List.mem_append, List.mem_cons] at hkl
      rcases hkl with hkl | rfl | rfl | hkl
      · exact absurd hk (ne_end_of_spanning hsp (List.mem_append_left _ hkl) hm).1
      · exact absurd hk (hi'.trans_lt hm.1).ne
      · exact absurd hk (hj'.trans_lt hm.1).ne
      · exact absurd hk (ne_end_of_spanning hsp (List.mem_append_right _ hkl) hm).1
    · exact hy
    · exact absurd ⟨hm.1.le, hm.2.le⟩ (hnc c)
  have hsides := (ho h ⟨hm.1.le, le_rfl⟩).1
  have hA : ∀ y ∈ A, C.place y h 0 < L.pos (Shape.eventNode b) 0 := fun y hy => by
    rw [hpos]
    exact (List.pairwise_append.1 hsides).2.2 y hy i List.mem_cons_self
  have hB : ∀ y ∈ B, L.pos (Shape.eventNode b) 0 < C.place y h 0 := fun y hy => by
    rw [hpos]
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hsides).2.1).1 y hy
  have hAB := hR.crossing_iff_of_sides hL hs hreg hlt hsp rfl hm hA hB fun y hy => by
    have hk := hl.2 y (hy.1.trans hm.2.le) (hm.1.le.trans hy.2)
    simp only [List.mem_append, List.mem_cons] at hk ⊢
    rcases hk with hk | rfl | rfl | hk
    exacts [.inl (.inl hk), .inr hpos.symm, .inr (hij.symm.trans hpos.symm), .inl (.inr hk)]
  have h2 : (L.eventAt b).event.src.length = 2 := by rw [hg]; rfl
  have h0 : (L.eventAt b).event.tgt.length = 0 := by rw [hg]; rfl
  let j₀ : Fin (L.eventAt b).event.src.length := ⟨0, by omega⟩
  let j₁ : Fin (L.eventAt b).event.src.length := ⟨1, by omega⟩
  have hmem : ∀ k, strand ((L.eventAt b).below k) = i ∨ strand ((L.eventAt b).below k) = j := by
    intro k
    have e := hR.hi_eq hL hs hreg k fun k' => absurd k'.2 (by omega)
    have hkl := hl.2 (strand ((L.eventAt b).below k)) ((hlt _).le.trans (e.le.trans hm.2.le))
      (hm.1.le.trans e.ge)
    simp only [List.mem_append, List.mem_cons] at hkl
    rcases hkl with hkl | hkl | hkl | hkl
    · exact absurd e (ne_end_of_spanning hsp (List.mem_append_left _ hkl) hm).2
    · exact .inl hkl
    · exact .inr hkl
    · exact absurd e (ne_end_of_spanning hsp (List.mem_append_right _ hkl) hm).2
  have hdiff : strand ((L.eventAt b).below j₀) ≠ strand ((L.eventAt b).below j₁) := fun e =>
    absurd (congrArg Fin.val (hR.strand_below_injective hL hS e)) (by simp [j₀, j₁])
  have hx' : C.strandEnd (strand ((L.eventAt b).below j₀)) = x' := by
    have key : ∀ (g : Event κ Coupon), g = .maximum x' → ∀ k : Fin g.src.length, k.1 = 0 →
        g.src.get k = x' := by
      rintro _ rfl k hk
      obtain rfl : k = ⟨0, Nat.two_pos⟩ := Fin.ext hk
      rfl
    rw [hR.strandEnd, hL.segmentEnd_below]
    exact key _ hg j₀ rfl
  have hall : ∀ y, y ∈ [i, j] ↔ ∃ k, strand ((L.eventAt b).below k) = y := by
    intro y
    refine ⟨fun hy => ?_, fun ⟨k, hk⟩ => hk ▸ by simpa using hmem k⟩
    rcases hmem j₀ with e₀ | e₀ <;> rcases hmem j₁ with e₁ | e₁ <;>
      first | exact absurd (e₀.trans e₁.symm) hdiff | skip
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> first | exact ⟨j₀, e₀⟩ | exact ⟨j₁, e₁⟩
  have hspan' : C.IsSpanning h q (A ++ [] ++ B) := fun y hy => by
    simp only [List.append_nil] at hy
    exact ⟨(hsp y hy).1.trans hm.1.le, (hsp y hy).2⟩
  have hspan : C.IsSpanning p h (A ++ [i, j] ++ B) := fun y hy => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (hy | rfl | rfl) | hy
    exacts [⟨(hsp y (List.mem_append_left _ hy)).1,
        hm.2.le.trans (hsp y (List.mem_append_left _ hy)).2⟩, ⟨hi', hi.ge⟩, ⟨hj', hj.ge⟩,
      ⟨(hsp y (List.mem_append_right _ hy)).1,
        hm.2.le.trans (hsp y (List.mem_append_right _ hy)).2⟩]
  have hlist' : ∀ y, C.lo y ≤ q → q < C.hi y → y ∈ A ++ [] ++ B := fun y h₁ h₂ => by
    have hk := hl.2 y h₁ ((hm.1.trans hm.2).le.trans h₂.le)
    simp only [List.mem_append, List.mem_cons, List.append_nil] at hk ⊢
    rcases hk with hk | rfl | rfl | hk
    exacts [.inl hk, absurd (hi ▸ h₂) hm.2.not_gt, absurd (hj ▸ h₂) hm.2.not_gt, .inr hk]
  have hlist : ∀ y, C.lo y ≤ p → p < C.hi y → y ∈ A ++ [i, j] ++ B := fun y h₁ h₂ => by
    simpa using hl.2 y (h₁.trans (hm.1.trans hm.2).le) h₂.le
  have hord₀ : ∀ t ∈ Ico p h, C.IsOrdered t (A ++ [i, j] ++ B) := fun t ht => by
    simpa using (ho t ⟨ht.1, ht.2.le⟩).1.insert_pair (ho t ⟨ht.1, ht.2.le⟩).2 (hlt' t ht)
  have hord' : ∀ t ∈ Ioc h q, C.IsOrdered t (A ++ [] ++ B) := fun t ht => by
    simpa using hord t ⟨hm.1.le.trans ht.1.le, ht.2⟩
  refine hR.wordIsotopic_slabWord_event hL hs hD hlt hG hS hq hAB (hord h ⟨hm.1.le, hm.2.le⟩) hA hB
    hall (fun y => by simp [Fin.forall_iff, h0]) hspan hspan' hlist hlist' hord₀ hord'
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hix, hjx]) ?_
  have htgt : (List.ofFn fun k => strand ((L.eventAt b).above k)) = [] := by simp [h0]
  rcases hmem j₀ with e₀ | e₀
  · have e₁ : strand ((L.eventAt b).below j₁) = j :=
      (hmem j₁).resolve_left fun e => hdiff (e₀.trans e.symm)
    obtain rfl : x' = x := hx'.symm.trans (e₀ ▸ hix)
    have hsrc : (List.ofFn fun k => strand ((L.eventAt b).below k)) = [i, j] := by
      refine List.ext_getElem (by simp [h2]) fun k hk hk' => ?_
      rcases k with _ | _ | k
      · simpa [j₀] using e₀
      · simpa [j₁] using e₁
      · simp at hk'
    have hslice : (L.eventAt b).event.drawnWord.map
        (Slice.whisker · (A.map C.strandEnd) (B.map C.strandEnd)) =
          [⟨A.map C.strandEnd, .cap x', B.map C.strandEnd⟩] := by
      rw [congrArg Event.drawnWord hg]
      simp [Event.drawnWord, Slice.whisker]
    rw [← hslice]
    refine hR.eventually_orderedCluster hL hS hAB (hord h ⟨hm.1.le, hm.2.le⟩) hA hB ?_
      (.of_forall fun _ => by rw [htgt]; exact List.Pairwise.nil)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.1)] with δ hδ
    rw [hsrc]
    exact (List.pairwise_append.1 (List.pairwise_append.1
      (hord₀ (h - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)).1).2.1
  · have e₁ : strand ((L.eventAt b).below j₁) = i :=
      (hmem j₁).resolve_right fun e => hdiff (e₀.trans e.symm)
    obtain rfl : x = x'.flip := by rw [← hx', e₀, hjx, TangleEnd.flip_flip]
    have hone := hord h ⟨hm.1.le, hm.2.le⟩
    have hc := hR.injective_others hL hS hAB hone
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm.1), Ioo_mem_nhdsGT (sub_pos.2 hS.lt_height)]
      with δ hδ hδ' hdr
    obtain ⟨el, er⟩ := hR.ends_clusterAt hc hAB hone hA hB δ
    rw [← el, ← er]
    refine exists_isWord_maximum_flip' hg hdr (j₀ := j₀) (j₁ := j₁) rfl rfl ?_
    have hlt₂ := hlt' (h - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    rw [← e₁, ← e₀, hR.place_x (hS.reaches_below hL j₁ ⟨by linarith [hδ'.2], by linarith [hδ'.1]⟩),
      hR.place_x (hS.reaches_below hL j₀ ⟨by linarith [hδ'.2], by linarith [hδ'.1]⟩)] at hlt₂
    exact sub_lt_sub_right hlt₂ _

omit hgp in
/-- The slab round a coupon gives the coupon. -/
theorem IsRead.wordIsotopic_slabWord_coupon {src tgt : List (TangleEnd κ)} {box : Coupon src tgt}
    (h : C.IsGenerator L.coupon S.label p q A B (.coupon box)) :
    WordIsotopic (L.endsAt p) (L.endsAt q) (L.slabWord p q a)
      [⟨A.map C.strandEnd, .coupon box, B.map C.strandEnd⟩] := by
  obtain ⟨c, below, above, hlab, hc, honly, hbs, hat, hb, ha, hpl, hl, hA, hB, hob, hoa⟩ := h
  obtain rfl : a = .inr c := (hS.eq_of_mem (.inr c) ⟨hc.1.le, hc.2.le⟩).symm
  set h := L.height (.inr c)
  have hpos : ∀ {y}, y ∈ below ++ above → C.place y h = L.pos (Shape.eventNode (.inr c)) :=
    fun hy => hpl _ hy
  have hAB := hR.crossing_iff_of_sides hL hs hreg hlt hsp (a := .inr c) rfl hc hA hB
    fun y hy => by
      have hk := hl.2 y (hy.1.trans hc.2.le) (hc.1.le.trans hy.2)
      simp only [List.mem_append] at hk ⊢
      rcases hk with ((hk | hk) | hk) | hk
      exacts [.inl (.inl hk), .inr (hpos (List.mem_append_left _ hk)),
        .inr (hpos (List.mem_append_right _ hk)), .inl (.inr hk)]
  have hbelow : ∀ y, y ∈ below ↔ ∃ k, strand ((L.eventAt (.inr c)).below k) = y := by
    intro y
    refine ⟨fun hy => ?_, fun ⟨k, hk⟩ => hk ▸ ?_⟩
    · exact hR.exists_below hL hs hreg ((hb y hy).1.trans_lt hc.1) (hb y hy).2.ge
        (hpos (List.mem_append_left _ hy))
    · obtain ⟨h₁, h₂, h₃⟩ := hR.leg_below hL hs k
      have hkl := hl.2 (strand ((L.eventAt (.inr c)).below k)) (h₁.le.trans hc.2.le)
        (hc.1.le.trans h₂)
      simp only [List.mem_append] at hkl
      rcases hkl with ((hkl | hkl) | hkl) | hkl
      · exact absurd (congrFun (congrArg WithLp.ofLp h₃) 0) (hA _ hkl).ne
      · exact hkl
      · exact absurd (ha _ hkl).1 h₁.ne
      · exact absurd (congrFun (congrArg WithLp.ofLp h₃) 0) (hB _ hkl).ne'
  have habove : ∀ y, y ∈ above ↔ ∃ k, strand ((L.eventAt (.inr c)).above k) = y := by
    intro y
    refine ⟨fun hy => ?_, fun ⟨k, hk⟩ => hk ▸ ?_⟩
    · exact hR.exists_above hL hs hreg (ha y hy).1.le (hc.2.trans_le (ha y hy).2)
        (hpos (List.mem_append_right _ hy))
    · obtain ⟨h₁, h₂, h₃⟩ := hR.leg_above hL hs k
      have hkl := hl.2 (strand ((L.eventAt (.inr c)).above k)) (h₁.trans hc.2.le)
        (hc.1.le.trans h₂.le)
      simp only [List.mem_append] at hkl
      rcases hkl with ((hkl | hkl) | hkl) | hkl
      · exact absurd (congrFun (congrArg WithLp.ofLp h₃) 0) (hA _ hkl).ne
      · exact absurd (hb _ hkl).2 h₂.ne'
      · exact hkl
      · exact absurd (congrFun (congrArg WithLp.ofLp h₃) 0) (hB _ hkl).ne'
  have hspan : C.IsSpanning p h (A ++ below ++ B) := fun y hy => by
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    exacts [⟨(hsp y (List.mem_append_left _ hy)).1,
        hc.2.le.trans (hsp y (List.mem_append_left _ hy)).2⟩, ⟨(hb y hy).1, (hb y hy).2.ge⟩,
      ⟨(hsp y (List.mem_append_right _ hy)).1,
        hc.2.le.trans (hsp y (List.mem_append_right _ hy)).2⟩]
  have hspan' : C.IsSpanning h q (A ++ above ++ B) := fun y hy => by
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    exacts [⟨(hsp y (List.mem_append_left _ hy)).1.trans hc.1.le,
        (hsp y (List.mem_append_left _ hy)).2⟩, ⟨(ha y hy).1.le, (ha y hy).2⟩,
      ⟨(hsp y (List.mem_append_right _ hy)).1.trans hc.1.le,
        (hsp y (List.mem_append_right _ hy)).2⟩]
  have hlist : ∀ y, C.lo y ≤ p → p < C.hi y → y ∈ A ++ below ++ B := fun y h₁ h₂ => by
    have hk := hl.2 y (h₁.trans (hc.1.trans hc.2).le) h₂.le
    simp only [List.mem_append] at hk ⊢
    rcases hk with ((hk | hk) | hk) | hk
    exacts [.inl (.inl hk), .inl (.inr hk), absurd (h₁.trans_lt hc.1) (ha y hk).1.not_lt,
      .inr hk]
  have hlist' : ∀ y, C.lo y ≤ q → q < C.hi y → y ∈ A ++ above ++ B := fun y h₁ h₂ => by
    have hk := hl.2 y h₁ ((hc.1.trans hc.2).le.trans h₂.le)
    simp only [List.mem_append] at hk ⊢
    rcases hk with ((hk | hk) | hk) | hk
    exacts [.inl (.inl hk), absurd (hc.2.trans h₂) (hb y hk).2.not_gt, .inl (.inr hk), .inr hk]
  refine hR.wordIsotopic_slabWord_event hL hs hD hlt hG hS hq hAB
    (hord h ⟨hc.1.le, hc.2.le⟩) hA hB hbelow habove hspan hspan' hlist hlist' hob hoa
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hbs, hat]) ?_
  have hslice : (L.eventAt (.inr c)).event.drawnWord.map
      (Slice.whisker · (A.map C.strandEnd) (B.map C.strandEnd)) =
        [⟨A.map C.strandEnd, .coupon box, B.map C.strandEnd⟩] := by
    rw [show (L.eventAt (.inr c)).event = .coupon ⟨src, tgt, box⟩ from congrArg Event.coupon hlab]
    simp [Event.drawnWord, Slice.whisker]
  rw [← hslice]
  refine hR.eventually_orderedCluster hL hS hAB (hord h ⟨hc.1.le, hc.2.le⟩) hA hB ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hS.lt_height)] with δ hδ
    have hm := (hL.isShaped_clusterAt (hS.isSloped hL) hδ.1).1
    refine List.pairwise_ofFn.2 fun k k' hkk => ?_
    rw [hR.place_x (hS.reaches_below hL k ⟨by linarith [hδ.2], by linarith [hδ.1]⟩),
      hR.place_x (hS.reaches_below hL k' ⟨by linarith [hδ.2], by linarith [hδ.1]⟩)]
    exact (sub_lt_sub_iff_right _).1 (hm hkk)
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hS.height_lt)] with δ hδ
    have hm := (hL.isShaped_clusterAt (hS.isSloped hL) hδ.1).2.1
    refine List.pairwise_ofFn.2 fun k k' hkk => ?_
    rw [hR.place_x (hS.reaches_above hL k ⟨by linarith [hδ.1], by linarith [hδ.2]⟩),
      hR.place_x (hS.reaches_above hL k' ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)]
    exact (sub_lt_sub_iff_right _).1 (hm hkk)

end Layout

end Canon.Skein.RibbonLevel

end
