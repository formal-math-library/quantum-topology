import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingLevel
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnChart
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventShape

/-!
# Layouts read on a chart

A chart reads a layout when every segment lies on one strand of the chart. At a height the
segments through it are then the strands there, and at a vertex or a coupon the strands of the
legs meet in its point.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsRead`: every segment lies on a strand of the chart.
* `Canon.Skein.RibbonLevel.Layout.IsFramedLeft`: framings are to the left of the segments.

## Main statements

* `Canon.Skein.RibbonLevel.Layout.IsRead.exists_node_at_end`: ends of strands are at nodes.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable (L : Layout S)

/-- Seen from the positive third direction the framings are to the left of the segments. -/
def IsFramedLeft : Prop :=
  ∀ k b, 0 < L.dir k 0 * L.frame k b 1 - L.dir k 1 * L.frame k b 0

/-- Every segment lies on one strand of the chart, with its colour and direction, and every inner
height of a strand is reached by a segment on it. -/
structure IsRead (C : Chart κ) (strand : Fin S.numSegments → Fin C.size) : Prop where
  lo_le : ∀ k, C.lo (strand k) ≤ L.pos (L.lowNode k) 1
  le_hi : ∀ k, L.pos (L.highNode k) 1 ≤ C.hi (strand k)
  place : ∀ k h, L.Reaches k h → L.point k (L.paramAt k h) = C.place (strand k) h
  strandEnd : ∀ k, C.strandEnd (strand k) = L.segmentEnd k
  exists_reaches : ∀ i, ∀ h ∈ Ioo (C.lo i) (C.hi i), ∃ k, L.Reaches k h ∧ strand k = i

variable {L}

/-- A segment framed to the left is framed as in a drawing at every height that it reaches. -/
theorem IsFramedLeft.levelPoint_left (hD : L.IsFramedLeft) {k : Fin S.numSegments} {h' : ℝ}
    (hk : L.Reaches k h') (h : ℝ) :
    bif (L.segmentEnd k).2 then (L.levelPoint k h h').2.1 < 0
      else 0 < (L.levelPoint k h h').2.1 := by
  have hd := hk.2
  obtain ⟨h₀, h₁⟩ := L.paramAt_mem hk
  set t := L.paramAt k h'
  have hD' : 0 < L.dir k 0 * L.frameAt k t 1 - L.dir k 1 * L.frameAt k t 0 := by
    have f₀ := hD k false
    have f₁ := hD k true
    simp only [frameAt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases h₁.eq_or_lt with e | e
    · simpa [e] using f₁
    · nlinarith [mul_pos (sub_pos.2 e) f₀, mul_nonneg h₀ f₁.le]
  have hx : (L.levelPoint k h h').2.1 =
      -(L.dir k 0 * L.frameAt k t 1 - L.dir k 1 * L.frameAt k t 0) / L.dir k 1 := by
    simp only [levelPoint, horizontalPart, planeCoords, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  rw [hx]
  rcases hd.lt_or_gt with hd | hd
  · simp only [segmentEnd, decide_eq_false hd.not_gt, cond_false]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hD') hd
  · simp only [segmentEnd, decide_eq_true hd, cond_true]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hD') hd

variable {C : Chart κ} {strand : Fin S.numSegments → Fin C.size}

/-- The place of a segment at a height is that of its strand. -/
theorem IsRead.levelPoint_fst (hR : L.IsRead C strand) {k : Fin S.numSegments} {h : ℝ}
    (hk : L.Reaches k h) (h' : ℝ) :
    (L.levelPoint k h h').1 = planeCoords (C.place (strand k) h) := by
  rw [levelPoint, hR.place k h hk]

/-- A height of a segment is one of its strand. -/
theorem IsRead.mem_strand (hR : L.IsRead C strand) {k : Fin S.numSegments} {h : ℝ}
    (hk : L.Reaches k h) : h ∈ Icc (C.lo (strand k)) (C.hi (strand k)) :=
  ⟨(hR.lo_le k).trans ((L.reaches_iff hk.2).1 hk).1,
    ((L.reaches_iff hk.2).1 hk).2.trans (hR.le_hi k)⟩

variable (hL : L.IsAdmissible) (hR : L.IsRead C strand)
include hL hR

/-- Away from vertices and coupons the segments are told apart by their strands. -/
theorem IsRead.strand_injective {k k' : Fin S.numSegments} {h : ℝ} (hk : L.Reaches k h)
    (hk' : L.Reaches k' h) (hh : ∀ a, L.height a ≠ h) (e : strand k = strand k') : k = k' :=
  hL.levelPoint_injective (g := h) (g' := h) hk hk' hh
    (by rw [hR.levelPoint_fst hk, hR.levelPoint_fst hk', e])

omit hL in
/-- At the node of a leg its strand is at the node. -/
theorem IsRead.place_node (hs : L.HasSlopes) {k : Fin S.numSegments} {b : Bool} :
    C.place (strand k) (L.pos (S.node k b) 1) = L.pos (S.node k b) := by
  have hk : L.Reaches k (L.pos (S.node k b) 1) := ⟨by cases b <;> simp, hs k⟩
  rw [← hR.place k _ hk, L.paramAt_node (hs k)]
  cases b <;> simp

omit hL in
/-- An end of a strand inside the cube is the height of a vertex or coupon, which is there. -/
theorem IsRead.exists_node_at_end (hs : L.HasSlopes) {i : Fin C.size} (hi : C.lo i < C.hi i)
    {m : ℝ} (hm : m = C.lo i ∨ m = C.hi i) (hI : m ∈ Ioo (-1 : ℝ) 1) :
    ∃ a, L.height a = m ∧ L.pos (Shape.eventNode a) = C.place i m := by
  classical
  obtain ⟨ε, hε, hfree, hε₁, hε₂⟩ : ∃ ε > 0,
      (∀ a, L.height a ≠ m → ε < |L.height a - m|) ∧ ε < 1 - m ∧ ε < m + 1 := by
    obtain ⟨ε, ⟨h₁, h₂, h₃⟩, h₀⟩ := ((Filter.eventually_all.2 fun a : S.EventNode =>
      Filter.eventually_imp_distrib_left.2 fun h : L.height a ≠ m =>
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 h))) :
          ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x < |L.height a - m|)).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.2 hI.2))).and
        (eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds (show (0 : ℝ) < m + 1 by linarith [hI.1]))))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
    exact ⟨ε, h₀, h₁, h₂, h₃⟩
  obtain ⟨h, hh, hhi⟩ : ∃ h ∈ Ioo (C.lo i) (C.hi i), |h - m| ≤ ε := by
    rcases hm with rfl | rfl
    · refine ⟨min (C.lo i + ε) ((C.lo i + C.hi i) / 2), ⟨lt_min (by linarith) (by linarith),
        (min_le_right _ _).trans_lt (by linarith)⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.2 (le_min (by linarith) (by linarith)))]
      linarith [min_le_left (C.lo i + ε) ((C.lo i + C.hi i) / 2)]
    · refine ⟨max (C.hi i - ε) ((C.lo i + C.hi i) / 2), ⟨(by linarith : _ < _).trans_le
        (le_max_right _ _), max_lt (by linarith) (by linarith)⟩, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.2 (max_le (by linarith) (by linarith)))]
      linarith [le_max_left (C.hi i - ε) ((C.lo i + C.hi i) / 2)]
  obtain ⟨k, hk, rfl⟩ := hR.exists_reaches i h hh
  obtain ⟨h₁, h₂⟩ := (L.reaches_iff (hs k)).1 hk
  obtain ⟨b, hb⟩ : ∃ b, |L.pos (S.node k b) 1 - m| ≤ ε := by
    rw [abs_le] at hhi
    have h₃ := hR.lo_le k
    have h₄ := hR.le_hi k
    rcases hm with rfl | rfl
    · exact ⟨decide (L.dir k 1 < 0), abs_le.2 ⟨by change _ ≤ L.pos (L.lowNode k) 1 - _; linarith,
        by change L.pos (L.lowNode k) 1 - _ ≤ _; linarith⟩⟩
    · exact ⟨decide (0 < L.dir k 1), abs_le.2 ⟨by change _ ≤ L.pos (L.highNode k) 1 - _; linarith,
        by change L.pos (L.highNode k) 1 - _ ≤ _; linarith⟩⟩
  obtain ⟨a, ha⟩ | ⟨j, hj⟩ := S.exists_eventNode_or_end (S.node k b)
  · have he : L.height a = m := by
      by_contra hne
      have := hfree a hne
      rw [L.height_eq, ha] at this
      linarith
    refine ⟨a, he, ?_⟩
    have e := hR.place_node (k := k) (b := b) hs
    rw [← ha, ← L.height_eq, he] at e
    exact e.symm
  · rcases j with j | j <;> simp [hj, pos, abs_le] at hb <;> linarith [hb.1, hb.2]

end Layout

end Canon.Skein.RibbonLevel

end
