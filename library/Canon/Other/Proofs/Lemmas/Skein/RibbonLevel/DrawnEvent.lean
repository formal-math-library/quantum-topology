import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnSlab

/-!
# Vertices and coupons on the strands of a chart

At the height of a vertex or a coupon a strand of the chart through its point carries a leg, and
every other strand a segment through that height. So the chart tells the strands of the legs from
the others, and which legs there are.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.exists_below`,
  `Canon.Skein.RibbonLevel.Layout.IsRead.exists_above`: strands through an event carry legs.
* `Canon.Skein.RibbonLevel.Layout.IsRead.crossing_strand_iff`: the other strands.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L : Layout S} {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}
  (hR : L.IsRead C strand) (hL : L.IsAdmissible) (hs : L.HasSlopes)
include hR hs

/-- A strand that comes up to a height carries a segment that does. -/
theorem IsRead.exists_segment_below {i : Fin C.size} {h : ℝ} (hi : C.lo i < h)
    (hh : h ≤ C.hi i) :
    ∃ k, strand k = i ∧ L.pos (L.lowNode k) 1 < h ∧ h ≤ L.pos (L.highNode k) 1 := by
  classical
  set U : Set ℝ := ⋃ k ∈ {k | strand k = i ∧ L.pos (L.lowNode k) 1 < h},
    Icc (L.pos (L.lowNode k) 1) (L.pos (L.highNode k) 1)
  have hU : IsClosed U := Set.Finite.isClosed_biUnion (Set.toFinite _) fun _ _ => isClosed_Icc
  have hsub : Ioo (C.lo i) h ⊆ U := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := hR.exists_reaches i y ⟨hy.1, hy.2.trans_le hh⟩
    obtain ⟨h₁, h₂⟩ := (L.reaches_iff (hs k)).1 hk
    exact mem_biUnion (x := k) ⟨rfl, h₁.trans_lt hy.2⟩ ⟨h₁, h₂⟩
  have := hU.closure_subset_iff.2 hsub (by rw [closure_Ioo hi.ne]; exact right_mem_Icc.2 hi.le)
  simp only [U, mem_iUnion, mem_ofPred_eq] at this
  obtain ⟨k, ⟨hk, hlow⟩, -, hk'⟩ := this
  exact ⟨k, hk, hlow, hk'⟩

variable (hreg : L.IsRegular) {a : S.EventNode}
include hL

omit hs in
/-- A segment through the height of an event is not at its point. -/
theorem IsRead.place_ne (k : L.Crossing (L.height a)) :
    C.place (strand k.1) (L.height a) ≠ L.pos (Shape.eventNode a) := fun e =>
  hL.levelPoint_ne_centre a k (L.height a)
    (by rw [hR.levelPoint_fst (L.reaches_of_crossing k), e])

include hreg

omit hR hs in
/-- A node inside the cube at the height of an event is that event. -/
theorem node_eq_of_height {n : S.Node} (hn : L.pos n 1 = L.height a) :
    n = Shape.eventNode a := by
  obtain ⟨b, rfl⟩ | ⟨j, rfl⟩ := S.exists_eventNode_or_end n
  · rw [← L.height_eq] at hn
    rw [hreg hn]
  · have := hL.height_mem a
    rw [← hn] at this
    rcases j with j | j <;> simp [pos] at this

/-- A strand up to the height of an event carries a segment through it or a leg below. -/
theorem IsRead.crossing_or_below {i : Fin C.size} (hi : C.lo i < L.height a)
    (hh : L.height a ≤ C.hi i) :
    (∃ k : L.Crossing (L.height a), strand k.1 = i) ∨
      ∃ j, strand ((L.eventAt a).below j) = i := by
  obtain ⟨k, hk, hlow, hhigh⟩ := hR.exists_segment_below hs hi hh
  rcases hhigh.lt_or_eq with hlt | heq
  · exact .inl ⟨⟨k, (L.crossing_iff (hs k)).2 ⟨hlow, hlt⟩⟩, hk⟩
  · obtain ⟨j, hj⟩ := (hL.mem_below_iff (fun k b _ => hs k) k).2
        (node_eq_of_height hL hreg heq.symm)
    exact .inr ⟨j, by rw [hj, hk]⟩

/-- A strand on from the height of an event carries a segment through it or a leg above. -/
theorem IsRead.crossing_or_above {i : Fin C.size} (hi : C.lo i ≤ L.height a)
    (hh : L.height a < C.hi i) :
    (∃ k : L.Crossing (L.height a), strand k.1 = i) ∨
      ∃ j, strand ((L.eventAt a).above j) = i := by
  obtain ⟨⟨k, hlow, hhigh⟩, hk⟩ :=
    hR.exists_across hL hs ⟨(hL.height_mem a).1.le, (hL.height_mem a).2⟩ ⟨hi, hh⟩
  rcases hlow.lt_or_eq with hlt | heq
  · exact .inl ⟨⟨k, (L.crossing_iff (hs k)).2 ⟨hlt, hhigh⟩⟩, hk⟩
  · obtain ⟨j, hj⟩ := (hL.mem_above_iff (fun k b _ => hs k) k).2 (node_eq_of_height hL hreg heq)
    exact .inr ⟨j, by rw [hj]; exact hk⟩

/-- A strand that comes up to the point of an event carries a leg below. -/
theorem IsRead.exists_below {i : Fin C.size} (hi : C.lo i < L.height a)
    (hh : L.height a ≤ C.hi i) (he : C.place i (L.height a) = L.pos (Shape.eventNode a)) :
    ∃ j, strand ((L.eventAt a).below j) = i :=
  (hR.crossing_or_below hL hs hreg hi hh).resolve_left fun ⟨k, hk⟩ =>
    hR.place_ne hL k (hk.symm ▸ he)

/-- A strand that goes on from the point of an event carries a leg above. -/
theorem IsRead.exists_above {i : Fin C.size} (hi : C.lo i ≤ L.height a)
    (hh : L.height a < C.hi i) (he : C.place i (L.height a) = L.pos (Shape.eventNode a)) :
    ∃ j, strand ((L.eventAt a).above j) = i :=
  (hR.crossing_or_above hL hs hreg hi hh).resolve_left fun ⟨k, hk⟩ =>
    hR.place_ne hL k (hk.symm ▸ he)

omit hreg

/-- The strand of a leg below: it comes from lower down and is at the point of the event. -/
theorem IsRead.leg_below (j : Fin (L.eventAt a).event.src.length) :
    C.lo (strand ((L.eventAt a).below j)) < L.height a ∧
      L.height a ≤ C.hi (strand ((L.eventAt a).below j)) ∧
      C.place (strand ((L.eventAt a).below j)) (L.height a) = L.pos (Shape.eventNode a) := by
  have hk := (hL.mem_below_iff (fun k b _ => hs k) _).1 ⟨j, rfl⟩
  have hlt := L.pos_lowNode_lt_highNode (hs ((L.eventAt a).below j))
  have hp := hR.place_node hs (k := (L.eventAt a).below j)
    (b := decide (0 < L.dir ((L.eventAt a).below j) 1))
  rw [show S.node ((L.eventAt a).below j) _ = Shape.eventNode a from hk] at hp
  rw [hk] at hlt
  rw [← L.height_eq] at hp hlt
  refine ⟨(hR.lo_le _).trans_lt hlt, ?_, hp⟩
  have := hR.le_hi ((L.eventAt a).below j)
  rwa [hk, ← L.height_eq] at this

/-- The strand of a leg above: it goes higher up and is at the point of the event. -/
theorem IsRead.leg_above (j : Fin (L.eventAt a).event.tgt.length) :
    C.lo (strand ((L.eventAt a).above j)) ≤ L.height a ∧
      L.height a < C.hi (strand ((L.eventAt a).above j)) ∧
      C.place (strand ((L.eventAt a).above j)) (L.height a) = L.pos (Shape.eventNode a) := by
  have hk := (hL.mem_above_iff (fun k b _ => hs k) _).1 ⟨j, rfl⟩
  have hlt := L.pos_lowNode_lt_highNode (hs ((L.eventAt a).above j))
  have hp := hR.place_node hs (k := (L.eventAt a).above j)
    (b := decide (L.dir ((L.eventAt a).above j) 1 < 0))
  rw [show S.node ((L.eventAt a).above j) _ = Shape.eventNode a from hk] at hp
  rw [hk] at hlt
  rw [← L.height_eq] at hp hlt
  refine ⟨?_, hlt.trans_le (hR.le_hi _), hp⟩
  have := hR.lo_le ((L.eventAt a).above j)
  rwa [hk, ← L.height_eq] at this

/-- Only legs below, and a strand of one of them ends at the event. -/
theorem IsRead.hi_eq (hreg : L.IsRegular) (j : Fin (L.eventAt a).event.src.length)
    (hno : ∀ j', strand ((L.eventAt a).above j') ≠ strand ((L.eventAt a).below j)) :
    C.hi (strand ((L.eventAt a).below j)) = L.height a := by
  obtain ⟨h₁, h₂, h₃⟩ := hR.leg_below hL hs j
  refine le_antisymm (not_lt.1 fun hlt => ?_) h₂
  obtain ⟨j', hj'⟩ := hR.exists_above hL hs hreg h₁.le hlt h₃
  exact hno j' hj'

/-- Only legs above, and a strand of one of them begins at the event. -/
theorem IsRead.lo_eq (hreg : L.IsRegular) (j : Fin (L.eventAt a).event.tgt.length)
    (hno : ∀ j', strand ((L.eventAt a).below j') ≠ strand ((L.eventAt a).above j)) :
    C.lo (strand ((L.eventAt a).above j)) = L.height a := by
  obtain ⟨h₁, h₂, h₃⟩ := hR.leg_above hL hs j
  refine le_antisymm h₁ (not_lt.1 fun hlt => ?_)
  obtain ⟨j', hj'⟩ := hR.exists_below hL hs hreg hlt h₂.le h₃
  exact hno j' hj'

omit hs in
/-- Different legs below lie on different strands. -/
theorem IsRead.strand_below_injective {p q : ℝ} (hS : L.IsSlab a p q) :
    Function.Injective fun j => strand ((L.eventAt a).below j) := fun i j e =>
  hL.below_injective a <| hR.strand_injective hL
    (hS.reaches_below hL i ⟨le_rfl, hS.lt_height.le⟩)
    (hS.reaches_below hL j ⟨le_rfl, hS.lt_height.le⟩)
    (hS.height_ne (left_mem_Icc.2 (hS.lt_height.trans hS.height_lt).le) hS.lt_height.ne) e

omit hs in
/-- Different legs above lie on different strands. -/
theorem IsRead.strand_above_injective {p q : ℝ} (hS : L.IsSlab a p q) :
    Function.Injective fun j => strand ((L.eventAt a).above j) := fun i j e =>
  hL.above_injective a <| hR.strand_injective hL
    (hS.reaches_above hL i ⟨hS.height_lt.le, le_rfl⟩)
    (hS.reaches_above hL j ⟨hS.height_lt.le, le_rfl⟩)
    (hS.height_ne (right_mem_Icc.2 (hS.lt_height.trans hS.height_lt).le) hS.height_lt.ne') e

/-- The strands with a segment through the height of an event are those there that are not at
its point. -/
theorem IsRead.crossing_strand_iff (hreg : L.IsRegular) (hlt : ∀ i, C.lo i < C.hi i)
    (i : Fin C.size) :
    (∃ k : L.Crossing (L.height a), strand k.1 = i) ↔
      L.height a ∈ Icc (C.lo i) (C.hi i) ∧
        C.place i (L.height a) ≠ L.pos (Shape.eventNode a) := by
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ⟨hR.mem_strand (L.reaches_of_crossing k), hR.place_ne hL k⟩,
    fun ⟨⟨h₁, h₂⟩, hne⟩ => ?_⟩
  rcases h₁.lt_or_eq with h₁' | h₁'
  · refine (hR.crossing_or_below hL hs hreg h₁' h₂).resolve_right fun ⟨j, hj⟩ => hne ?_
    exact hj ▸ (hR.leg_below hL hs j).2.2
  · refine (hR.crossing_or_above hL hs hreg h₁ (h₁' ▸ hlt i)).resolve_right
      fun ⟨j, hj⟩ => hne ?_
    exact hj ▸ (hR.leg_above hL hs j).2.2

end Layout

end Canon.Skein.RibbonLevel

end
