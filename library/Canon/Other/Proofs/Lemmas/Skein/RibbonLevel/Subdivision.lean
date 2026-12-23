import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Curves
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Polygons inscribed in systems of curves

Every circle and every arc is cut at `N + 1` equal steps of its parameter; the polygon through
these points is a layout of one shape, and the grid of a layout of this shape reads its nodes
along the curves.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.shape`: the shape of the inscribed polygons.
* `Canon.Skein.RibbonLevel.Strands.Family.polygon`: the polygon inscribed at a time.
* `Canon.Skein.RibbonLevel.Strands.grid`: the nodes of a layout along a curve.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace Shape

variable (S : Shape κ Coupon)

/-- A segment begins at a vertex exactly when it is the departing segment of the vertex. -/
lemma node_false_eq_inl_iff {k : Fin S.numSegments} {v : Fin S.numVertices} :
    S.node k false = .inl v ↔ S.segmentAt v false = k := by
  rw [segmentAt, Equiv.symm_apply_eq]
  rcases h : S.tail k with w | ⟨(⟨c, p⟩ | a), ha⟩ <;> simp [node, h, stopNode, eq_comm]

/-- A segment finishes at a vertex exactly when it is the arriving segment of the vertex. -/
lemma node_true_eq_inl_iff {k : Fin S.numSegments} {v : Fin S.numVertices} :
    S.node k true = .inl v ↔ S.segmentAt v true = k := by
  rw [segmentAt, Equiv.symm_apply_eq]
  rcases h : S.head k with w | ⟨(⟨c, p⟩ | a), ha⟩ <;> simp [node, h, stopNode, eq_comm]

end Shape

namespace Strands

variable (K : Strands κ Coupon) (N : ℕ)

/-- The circles, then the arcs. -/
abbrev Curve : Type := Fin K.numLoops ⊕ Fin K.numEdges

/-- The inner nodes of the subdivided curves: `N + 1` on a circle and `N` on an arc. -/
abbrev Corner : Type := (Fin K.numLoops × Fin (N + 1)) ⊕ (Fin K.numEdges × Fin N)

/-- The pieces of the subdivided curves. -/
abbrev Piece : Type := K.Curve × Fin (N + 1)

/-- The numbering of the inner nodes. -/
def cornerEquiv : K.Corner N ≃ Fin (K.numLoops * (N + 1) + K.numEdges * N) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- The numbering of the pieces. -/
def pieceEquiv : K.Piece N ≃ Fin ((K.numLoops + K.numEdges) * (N + 1)) :=
  (finSumFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Each piece begins at its own inner node, the first piece of an arc at the arc's beginning. -/
def pieceTail : K.Piece N ≃ K.Corner N ⊕ Fin K.numEdges where
  toFun p := Sum.elim (fun i => .inl (.inl (i, p.2)))
    (fun i => Fin.cases (.inr i) (fun j => .inl (.inr (i, j))) p.2) p.1
  invFun := Sum.elim (Sum.elim (fun q => (.inl q.1, q.2)) fun q => (.inr q.1, q.2.succ))
    fun i => (.inr i, 0)
  left_inv := by
    rintro ⟨i | i, j⟩
    · rfl
    · induction j using Fin.cases <;> rfl
  right_inv := by
    rintro ((⟨i, j⟩ | ⟨i, j⟩) | i) <;> rfl

/-- Each piece finishes at the next inner node, the last piece of an arc at the arc's end. -/
def pieceHead : K.Piece N ≃ K.Corner N ⊕ Fin K.numEdges where
  toFun p := Sum.elim (fun i => .inl (.inl (i, p.2 + 1)))
    (fun i => Fin.lastCases (.inr i) (fun j => .inl (.inr (i, j))) p.2) p.1
  invFun := Sum.elim (Sum.elim (fun q => (.inl q.1, q.2 - 1)) fun q => (.inr q.1, q.2.castSucc))
    fun i => (.inr i, Fin.last N)
  left_inv := by
    rintro ⟨i | i, j⟩
    · simp
    · induction j using Fin.lastCases <;> simp
  right_inv := by
    rintro ((⟨i, j⟩ | ⟨i, j⟩) | i) <;> simp

/-- The shape of the polygons with `N + 1` pieces inscribed in each curve. -/
def shape : Shape κ Coupon where
  numVertices := K.numLoops * (N + 1) + K.numEdges * N
  numCoupons := K.numCoupons
  numBottom := K.numBottom
  numTop := K.numTop
  numSegments := (K.numLoops + K.numEdges) * (N + 1)
  label := K.label
  bottom := K.bottom
  top := K.top
  colour k := Sum.elim K.loopColour K.edgeColour ((K.pieceEquiv N).symm k).1
  tail := (K.pieceEquiv N).symm.trans ((K.pieceTail N).trans ((K.cornerEquiv N).sumCongr K.tail))
  head := (K.pieceEquiv N).symm.trans ((K.pieceHead N).trans ((K.cornerEquiv N).sumCongr K.head))
  colour_vertex v := by
    obtain ⟨(⟨i, j⟩ | ⟨i, j⟩), rfl⟩ := (K.cornerEquiv N).surjective v <;>
      simp [pieceTail, pieceHead]
  colour_tail a := by
    obtain ⟨i, rfl⟩ := K.tail.surjective a
    simpa [pieceTail] using K.colour_tail i
  colour_head a := by
    obtain ⟨i, rfl⟩ := K.head.surjective a
    simpa [pieceHead] using K.colour_head i

/-- A piece as a segment of the shape. -/
def segment (e : K.Curve) (j : Fin (N + 1)) : Fin (K.shape N).numSegments :=
  K.pieceEquiv N (e, j)

/-- An inner node as a vertex of the shape. -/
def vertexOf (q : K.Corner N) : Fin (K.shape N).numVertices := K.cornerEquiv N q

/-- Every segment is a piece of one curve. -/
lemma exists_segment_eq (k : Fin (K.shape N).numSegments) : ∃ e j, K.segment N e j = k :=
  ⟨_, _, (K.pieceEquiv N).apply_symm_apply k⟩

/-- The beginning of a piece. -/
lemma tail_segment (e : K.Curve) (j : Fin (N + 1)) :
    (K.shape N).tail (K.segment N e j) = (K.pieceTail N (e, j)).map (K.vertexOf N) K.tail := by
  change ((K.cornerEquiv N).sumCongr K.tail) (K.pieceTail N ((K.pieceEquiv N).symm _)) = _
  rw [segment, Equiv.symm_apply_apply]
  rfl

/-- The node at the beginning of a piece. -/
lemma node_segment_tail (e : K.Curve) (j : Fin (N + 1)) :
    (K.shape N).node (K.segment N e j) false = Sum.elim (fun q => .inl (K.vertexOf N q))
      (fun i => (K.shape N).stopNode (K.tail i).1) (K.pieceTail N (e, j)) := by
  rw [Shape.node, tail_segment]
  cases K.pieceTail N (e, j) <;> rfl

variable {K N} in
/-- The framing at the beginning of a piece. -/
lemma _root_.Canon.Skein.RibbonLevel.Layout.frame_segment_tail (L : Layout (K.shape N))
    (e : K.Curve) (j : Fin (N + 1)) :
    L.frame (K.segment N e j) false = Sum.elim (fun q => (L.vertex (K.vertexOf N q)).2)
      (fun i => L.stopFrame (K.tail i).1) (K.pieceTail N (e, j)) := by
  rw [Layout.frame, tail_segment]
  cases K.pieceTail N (e, j) <;> rfl

/-- The end of a piece. -/
lemma head_segment (e : K.Curve) (j : Fin (N + 1)) :
    (K.shape N).head (K.segment N e j) = (K.pieceHead N (e, j)).map (K.vertexOf N) K.head := by
  change ((K.cornerEquiv N).sumCongr K.head) (K.pieceHead N ((K.pieceEquiv N).symm _)) = _
  rw [segment, Equiv.symm_apply_apply]
  rfl

/-- The node at the end of a piece. -/
lemma node_segment_head (e : K.Curve) (j : Fin (N + 1)) :
    (K.shape N).node (K.segment N e j) true = Sum.elim (fun q => .inl (K.vertexOf N q))
      (fun i => (K.shape N).stopNode (K.head i).1) (K.pieceHead N (e, j)) := by
  rw [Shape.node, head_segment]
  cases K.pieceHead N (e, j) <;> rfl

variable {K N} in
/-- The framing at the end of a piece. -/
lemma _root_.Canon.Skein.RibbonLevel.Layout.frame_segment_head (L : Layout (K.shape N))
    (e : K.Curve) (j : Fin (N + 1)) :
    L.frame (K.segment N e j) true = Sum.elim (fun q => (L.vertex (K.vertexOf N q)).2)
      (fun i => L.stopFrame (K.head i).1) (K.pieceHead N (e, j)) := by
  rw [Layout.frame, head_segment]
  cases K.pieceHead N (e, j) <;> rfl

/-- A whole number as the number of a node of a circle. -/
def wrap (l : ℤ) : Fin (N + 1) :=
  ⟨(l % (N + 1 : ℤ)).toNat, by
    have h1 := Int.emod_nonneg l (b := (N + 1 : ℤ)) (by omega)
    have h2 := Int.emod_lt_of_pos l (b := (N + 1 : ℤ)) (by omega)
    omega⟩

/-- The place and framing of a node of a layout, counted along its curve. -/
def grid (L : Layout (K.shape N)) : K.Curve → ℤ → Point × Point
  | .inl i, l => L.vertex (K.vertexOf N (.inl (i, wrap N l)))
  | .inr i, l =>
    if h₀ : l ≤ 0 then (L.pos ((K.shape N).stopNode (K.tail i).1), L.stopFrame (K.tail i).1)
    else if h₁ : l ≤ (N : ℤ) then L.vertex (K.vertexOf N (.inr (i, ⟨(l - 1).toNat, by omega⟩)))
    else (L.pos ((K.shape N).stopNode (K.head i).1), L.stopFrame (K.head i).1)

variable {K N} (L : Layout (K.shape N)) (e : K.Curve) (j : Fin (N + 1))

/-- A piece begins at the node with its number. -/
lemma grid_tail : K.grid N L e j =
    (L.pos ((K.shape N).node (K.segment N e j) false), L.frame (K.segment N e j) false) := by
  rw [K.node_segment_tail N, L.frame_segment_tail]
  rcases e with i | i
  · have hw : wrap N (j : ℕ) = j := Fin.ext (by
      simp only [wrap]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp)
    simp [pieceTail, grid, hw, vertexOf, Layout.pos]
  · induction j using Fin.cases with
    | zero => simp [pieceTail, grid]
    | succ j =>
      have : ¬((j.succ : ℕ) : ℤ) ≤ 0 := by simp
      have h₁ : ((j.succ : ℕ) : ℤ) ≤ (N : ℤ) := by have := j.isLt; simp
      simp only [grid, dif_neg this, dif_pos h₁]
      simp [pieceTail, vertexOf, Layout.pos]

/-- A piece finishes at the node after its number. -/
lemma grid_head : K.grid N L e ((j : ℤ) + 1) =
    (L.pos ((K.shape N).node (K.segment N e j) true), L.frame (K.segment N e j) true) := by
  rw [K.node_segment_head N, L.frame_segment_head]
  rcases e with i | i
  · have hw : wrap N (((j : ℕ) : ℤ) + 1) = j + 1 := Fin.ext (by
      simp only [wrap, Fin.val_add_one]
      split_ifs with h
      · subst h; simp
      · have := Fin.val_lt_last h
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
    simp [pieceHead, grid, hw, vertexOf, Layout.pos]
  · induction j using Fin.lastCases with
    | last =>
      have h₀ : ¬((Fin.last N : ℕ) : ℤ) + 1 ≤ 0 := by simp
      have h₁ : ¬((Fin.last N : ℕ) : ℤ) + 1 ≤ (N : ℤ) := by simp
      simp only [grid, dif_neg h₀, dif_neg h₁]
      simp [pieceHead]
    | cast j =>
      have h₀ : ¬((j.castSucc : ℕ) : ℤ) + 1 ≤ 0 := by simp
      have h₁ : ((j.castSucc : ℕ) : ℤ) + 1 ≤ (N : ℤ) := by have := j.isLt; simp
      simp only [grid, dif_neg h₀, dif_pos h₁]
      simp [pieceHead, vertexOf, Layout.pos]

/-- The nodes of near layouts are near along the curves. -/
lemma dist_grid_le {L' : Layout (K.shape N)} {η : ℝ} (hη : 0 < η) (h : L.IsNear L' η)
    (e : K.Curve) (l : ℤ) : dist (K.grid N L' e l) (K.grid N L e l) ≤ η := by
  obtain ⟨hb, ht, hv, hc⟩ := h
  have key : ∀ a, dist (L'.pos ((K.shape N).stopNode a), L'.stopFrame a)
      (L.pos ((K.shape N).stopNode a), L.stopFrame a) ≤ η := by
    rintro (⟨c, _ | _⟩ | i | j)
    · exact max_le (hc c).le (by simp [Layout.stopFrame, hη.le])
    · exact max_le (hc c).le (by simp [Layout.stopFrame, hη.le])
    · simp [Shape.stopNode, Layout.pos, Layout.stopFrame, hb, hη.le]
    · simp [Shape.stopNode, Layout.pos, Layout.stopFrame, ht, hη.le]
  rcases e with i | i
  · exact (hv _).le
  · simp only [grid]
    split_ifs
    exacts [key _, (hv _).le, key _]

namespace Family

variable (F : K.Family)

/-- The place and framing of the curves at an inner node. -/
def cornerData (N : ℕ) (s : ℝ) : K.Corner N → Point × Point
  | .inl (i, j) => F.loop i (s, (j : ℕ) / (N + 1 : ℝ))
  | .inr (i, j) => F.edge i (s, ((j : ℕ) + 1) / (N + 1 : ℝ))

/-- The polygon with `N + 1` pieces inscribed in each curve at the time `s`. -/
def polygon (N : ℕ) (s : ℝ) : Layout (K.shape N) where
  vertex v := F.cornerData N s ((K.cornerEquiv N).symm v)
  coupon c := F.coupon c s
  bottom := F.bottom
  top := F.top

variable {F}

/-- A circle repeats after a whole number of periods. -/
lemma loop_add_intCast (i : Fin K.numLoops) (s t : ℝ) (m : ℤ) :
    F.loop i (s, t + m) = F.loop i (s, t) := by
  have h : Function.Periodic (fun u => F.loop i (s, u)) 1 := fun u => F.periodic i s u
  simpa using h.int_mul m t

/-- Along a circle the grid of an inscribed polygon lies on the circle. -/
lemma grid_polygon_loop (N : ℕ) (s : ℝ) (i : Fin K.numLoops) (l : ℤ) :
    K.grid N (F.polygon N s) (.inl i) l = F.curve (.inl i) s (l / (N + 1 : ℝ)) := by
  simp only [grid, polygon, vertexOf, Equiv.symm_apply_apply, cornerData, curve, Sum.elim_inl]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have h : ((l % (N + 1 : ℤ)).toNat : ℝ) = (l : ℝ) - (N + 1) * (l / (N + 1 : ℤ) : ℤ) := by
    have h0 := Int.toNat_of_nonneg (Int.emod_nonneg l (b := (N + 1 : ℤ)) (by omega))
    have h1 : (((l % (N + 1 : ℤ)).toNat : ℤ) : ℝ) = ((l % (N + 1 : ℤ) : ℤ) : ℝ) := by rw [h0]
    rw [Int.cast_natCast] at h1
    rw [h1, Int.emod_def]
    push_cast
    ring
  rw [← loop_add_intCast i s ((l : ℝ) / (N + 1)) (-(l / (N + 1 : ℤ)))]
  congr 2
  rw [wrap, h]
  push_cast
  field_simp
  ring

/-- A stop of an inscribed polygon is a stop of the family. -/
lemma polygon_stop (N : ℕ) (s : ℝ) (a : Stop K.label K.numBottom K.numTop) :
    ((F.polygon N s).pos ((K.shape N).stopNode a), (F.polygon N s).stopFrame a) =
      F.stopData s a := by
  rcases a with p | i | j <;> rfl

/-- Along an arc the grid of an inscribed polygon lies on the arc. -/
lemma grid_polygon_edge {s : ℝ} (hs : F.IsRibbon s) (N : ℕ) (i : Fin K.numEdges) {l : ℤ}
    (h₀ : 0 ≤ l) (h₁ : l ≤ N + 1) :
    K.grid N (F.polygon N s) (.inr i) l = F.curve (.inr i) s (l / (N + 1 : ℝ)) := by
  simp only [grid, curve, Sum.elim_inr, polygon_stop]
  split_ifs with h h'
  · obtain rfl : l = 0 := le_antisymm h h₀
    simp [hs.edge_zero i]
  · simp only [polygon, vertexOf, Equiv.symm_apply_apply, cornerData]
    congr 2
    have h2 : (((l - 1).toNat : ℤ) : ℝ) = ((l - 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [Int.cast_natCast] at h2
    rw [h2]
    push_cast
    ring
  · obtain rfl : l = N + 1 := by omega
    have hN : ((N : ℝ) + 1) / (N + 1) = 1 := div_self (by positivity)
    simp [hs.edge_one i, hN]

end Family

end Strands

end Canon.Skein.RibbonLevel

end
