import Canon.ToricCode.Region
import Mathlib.Data.ZMod.Basic

/-!
# Tests for rectangles on the square torus

A face is in the rectangle exactly when it is fewer than `a` steps to the right of the corner and
fewer than `b` steps above it, and an edge exactly when one of the two faces beside it is. The
numbers of faces and edges, the edges of a single face, the edges between the vertices of a
rectangle and the wrapped cases are computed, as are values of the covered part of the torus, which
contains a point inside a face exactly when the face is in the set.
-/

namespace ToricCode.RegionTest

variable {L : ℕ} [NeZero L]

/-- A horizontal edge is in exactly when the face above it or the face below it is. -/
theorem mem_rectangleEdges_horizontal (v : ZMod L × ZMod L) (a b : ℕ) (x y : ZMod L) :
    (x, y, (0 : Fin 2)) ∈ rectangleEdges v a b ↔
      (x, y) ∈ rectangleFaces v a b ∨ (x, y - 1) ∈ rectangleFaces v a b := by
  simp only [rectangleEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x', y', k⟩, hd, hf⟩
    fin_cases k <;>
      simp_all [CombinatorialMapB.squareTorus, CombinatorialMapB.ofTables,
        CombinatorialMapB.squareTorusEdge, CombinatorialMapB.squareTorusFace,
        sub_eq_iff_eq_add]
  · rintro (h | h)
    · exact ⟨(x, y, 0), rfl, by simpa [CombinatorialMapB.squareTorus, CombinatorialMapB.ofTables,
        CombinatorialMapB.squareTorusFace] using h⟩
    · exact ⟨(x + 1, y, 2), by simp [CombinatorialMapB.squareTorus, CombinatorialMapB.ofTables,
        CombinatorialMapB.squareTorusEdge], by simpa [CombinatorialMapB.squareTorus,
        CombinatorialMapB.ofTables, CombinatorialMapB.squareTorusFace] using h⟩

/-- A vertical edge is in exactly when the face to its right or the face to its left is. -/
theorem mem_rectangleEdges_vertical (v : ZMod L × ZMod L) (a b : ℕ) (x y : ZMod L) :
    (x, y, (1 : Fin 2)) ∈ rectangleEdges v a b ↔
      (x, y) ∈ rectangleFaces v a b ∨ (x - 1, y) ∈ rectangleFaces v a b := by
  simp only [rectangleEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x', y', k⟩, hd, hf⟩
    fin_cases k <;>
      simp_all [CombinatorialMapB.squareTorus, CombinatorialMapB.ofTables,
        CombinatorialMapB.squareTorusEdge, CombinatorialMapB.squareTorusFace,
        sub_eq_iff_eq_add]
  · rintro (h | h)
    · exact ⟨(x, y + 1, 3), by simp [CombinatorialMapB.squareTorus, CombinatorialMapB.ofTables,
        CombinatorialMapB.squareTorusEdge], by simpa [CombinatorialMapB.squareTorus,
        CombinatorialMapB.ofTables, CombinatorialMapB.squareTorusFace] using h⟩
    · exact ⟨(x, y, 1), rfl, by simpa [CombinatorialMapB.squareTorus, CombinatorialMapB.ofTables,
        CombinatorialMapB.squareTorusFace] using h⟩

/-- The face `(x, y)` is in the rectangle exactly when it is fewer than `a` steps to the right of
the lower left corner and fewer than `b` steps above it. -/
theorem mem_rectangleFaces_iff (v : ZMod L × ZMod L) (a b : ℕ) (x y : ZMod L) :
    (x, y) ∈ rectangleFaces v a b ↔ (x - v.1).val < a ∧ (y - v.2).val < b := by
  simp only [rectangleFaces, block, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.ext_iff]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, h1, h2⟩
    subst h1 h2
    simp only [add_sub_cancel_left, ZMod.val_natCast]
    exact ⟨(Nat.mod_le _ _).trans_lt hi, (Nat.mod_le _ _).trans_lt hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨((x - v.1).val, (y - v.2).val), ⟨hi, hj⟩, by simp, by simp⟩

omit [NeZero L] in
/-- An `a × b` rectangle with `a, b ≤ L` has `a b` faces. -/
theorem card_rectangleFaces (v : ZMod L × ZMod L) {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    (rectangleFaces v a b).card = a * b := by
  rw [rectangleFaces, block, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
    Finset.card_range]
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
  simp only [Prod.mk.injEq, add_right_inj, ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (hp.1.trans_le ha), Nat.mod_eq_of_lt (hq.1.trans_le ha),
    Nat.mod_eq_of_lt (hp.2.trans_le hb), Nat.mod_eq_of_lt (hq.2.trans_le hb)] at h
  exact Prod.ext h.1 h.2

omit [NeZero L] in
/-- The rectangle of one face is that face. -/
theorem rectangleFaces_one (v : ZMod L × ZMod L) : rectangleFaces v 1 1 = {v} := by
  simp [rectangleFaces, block]

/-- The lower left face of a wide rectangle is a face of it and its right neighbour too. -/
theorem rectangleFaces_two_one :
    rectangleFaces ((1, 2) : ZMod 4 × ZMod 4) 2 1 = {(1, 2), (2, 2)} := by
  decide +kernel

/-- The upper face of a tall rectangle is above the lower one. -/
theorem rectangleFaces_one_two :
    rectangleFaces ((1, 1) : ZMod 4 × ZMod 4) 1 2 = {(1, 1), (1, 2)} := by
  decide +kernel

/-- The edges of a single face on the `3 × 3` torus: bottom, top, left and right. -/
theorem rectangleEdges_one :
    rectangleEdges ((1, 1) : ZMod 3 × ZMod 3) 1 1 =
      {(1, 1, 0), (1, 2, 0), (1, 1, 1), (2, 1, 1)} := by
  decide +kernel

/-- A `2 × 1` rectangle has seven edges, the middle one included. -/
theorem rectangleEdges_two_one :
    (rectangleEdges ((1, 2) : ZMod 4 × ZMod 4) 2 1).card = 7 ∧
      ((2, 2, 1) : ZMod 4 × ZMod 4 × Fin 2) ∈ rectangleEdges ((1, 2) : ZMod 4 × ZMod 4) 2 1 ∧
      ((3, 2, 0) : ZMod 4 × ZMod 4 × Fin 2) ∉ rectangleEdges ((1, 2) : ZMod 4 × ZMod 4) 2 1 := by
  decide +kernel

/-- These seven are exactly the edges with both ends among the vertices of the rectangle. -/
theorem rectangleEdges_eq_endpoints :
    ∀ e, e ∈ rectangleEdges ((1, 2) : ZMod 4 × ZMod 4) 2 1 ↔
      ∀ d, (CombinatorialMapB.squareTorus 4).edge d = e →
        (CombinatorialMapB.squareTorus 4).vert d ∈
          ({(1, 2), (2, 2), (3, 2), (1, 3), (2, 3), (3, 3)} : Finset (ZMod 4 × ZMod 4)) :=
  by decide +kernel

/-- For `1 ≤ a, b` and `a + 2, b + 2 ≤ L` the horizontal and vertical edges of the rectangle are
exactly those with both ends among its vertices `v + (x, y)`, `x ≤ a`, `y ≤ b`. -/
theorem mem_rectangleEdges_iff_endpoints (v : ZMod L × ZMod L) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a + 2 ≤ L) (hb' : b + 2 ≤ L) (x y : ZMod L) :
    ((x, y, (0 : Fin 2)) ∈ rectangleEdges v a b ↔
        (x, y) ∈ block v (a + 1) (b + 1) ∧ (x + 1, y) ∈ block v (a + 1) (b + 1)) ∧
      ((x, y, (1 : Fin 2)) ∈ rectangleEdges v a b ↔
        (x, y) ∈ block v (a + 1) (b + 1) ∧ (x, y + 1) ∈ block v (a + 1) (b + 1)) := by
  have mem : ∀ (m n : ℕ) (p q : ZMod L),
      (p, q) ∈ block v m n ↔ (p - v.1).val < m ∧ (q - v.2).val < n := mem_rectangleFaces_iff v
  have step : ∀ (m : ℕ), 1 ≤ m → m + 2 ≤ L → ∀ p w : ZMod L,
      ((p - w).val < m + 1 ∧ (p + 1 - w).val < m + 1 ↔ (p - w).val < m) ∧
        ((p - w).val < m ∨ (p - 1 - w).val < m ↔ (p - w).val < m + 1) := by
    intro m h1 hm p w
    have : Fact (1 < L) := ⟨by omega⟩
    have h := (p - w).val_lt
    have e1 : (p + 1 - w).val = ((p - w).val + 1) % L := by
      rw [show p + 1 - w = p - w + 1 by ring, ZMod.val_add, ZMod.val_one]
    have e2 : (p - w).val = ((p - 1 - w).val + 1) % L := by
      conv_lhs => rw [show p - w = p - 1 - w + 1 by ring]
      rw [ZMod.val_add, ZMod.val_one]
    have h' := (p - 1 - w).val_lt
    constructor
    · rw [e1]
      rcases eq_or_ne ((p - w).val + 1) L with e | e
      · rw [e, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rcases eq_or_ne ((p - 1 - w).val + 1) L with e | e
      · rw [e, Nat.mod_self] at e2; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at e2; omega
  obtain ⟨hx1, hx2⟩ := step a ha ha' x v.1
  obtain ⟨hy1, hy2⟩ := step b hb hb' y v.2
  refine ⟨?_, ?_⟩
  · rw [mem_rectangleEdges_horizontal, rectangleFaces, mem, mem, mem, mem, ← and_or_left, hy2,
      ← hx1, and_and_and_comm, and_self]
  · rw [mem_rectangleEdges_vertical, rectangleFaces, mem, mem, mem, mem, ← or_and_right, hx2,
      ← hy1, and_and_and_comm, and_self]

/-- At width `L - 1` the rectangle has only the seven sides of its two faces, although nine edges
join two of its vertices: the two horizontal edges that close up round the torus run outside it. -/
theorem rectangleEdges_width_sub_one :
    (rectangleEdges ((0, 0) : ZMod 3 × ZMod 3) 2 1).card = 7 ∧
      ((2, 0, 0) : ZMod 3 × ZMod 3 × Fin 2) ∉ rectangleEdges ((0, 0) : ZMod 3 × ZMod 3) 2 1 ∧
      ((2, 1, 0) : ZMod 3 × ZMod 3 × Fin 2) ∉ rectangleEdges ((0, 0) : ZMod 3 × ZMod 3) 2 1 := by
  decide +kernel

/-- At full width the rectangle goes round the torus, and has the nine sides of its row. -/
theorem rectangleEdges_width_full :
    (rectangleEdges ((0, 0) : ZMod 3 × ZMod 3) 3 1).card = 9 ∧
      rectangleEdges ((0, 0) : ZMod 3 × ZMod 3) 0 1 = ∅ := by
  decide +kernel

/-- No faces cover nothing. -/
theorem closedRegion_empty : closedRegion (∅ : Finset (ZMod L × ZMod L)) = ∅ := by
  simp [closedRegion]

/-- All faces together cover the torus. -/
theorem closedRegion_univ : closedRegion (Finset.univ : Finset (ZMod L × ZMod L)) = Set.univ := by
  have : Fact (0 < (L : ℝ)) := ⟨by exact_mod_cast Nat.pos_of_neZero L⟩
  refine Set.eq_univ_of_forall fun q => ?_
  have key : ∀ r : AddCircle (L : ℝ), ∃ (n : ZMod L) (s : ℝ),
      s ∈ Set.Icc (n.val : ℝ) (n.val + 1) ∧ (s : AddCircle (L : ℝ)) = r := fun r => by
    obtain ⟨s, hs, rfl⟩ := AddCircle.coe_image_Ico_eq (L : ℝ) 0 ▸ Set.mem_univ r
    rw [zero_add] at hs
    have hfl : ⌊s⌋₊ < L := (Nat.floor_lt hs.1).2 hs.2
    refine ⟨(⌊s⌋₊ : ZMod L), s, ?_, rfl⟩
    rw [ZMod.val_natCast_of_lt hfl]
    exact ⟨Nat.floor_le hs.1, (Nat.lt_floor_add_one s).le⟩
  obtain ⟨n, s, hs, h₁⟩ := key q.1
  obtain ⟨m, t, ht, h₂⟩ := key q.2
  exact Set.mem_iUnion₂.2 ⟨(n, m), Finset.mem_univ _, (s, t), ⟨hs, ht⟩, Prod.ext h₁ h₂⟩

/-- The closed square of the last face holds the corner `(0, 0)`, across the seam of the torus,
and it holds the middle of its upper side. -/
theorem closedRegion_corner :
    (((0 : ℝ) : AddCircle ((3 : ℕ) : ℝ)), ((0 : ℝ) : AddCircle ((3 : ℕ) : ℝ))) ∈
        closedRegion ({(2, 2)} : Finset (ZMod 3 × ZMod 3)) ∧
      (((5 / 2 : ℝ) : AddCircle ((3 : ℕ) : ℝ)), ((3 : ℝ) : AddCircle ((3 : ℕ) : ℝ))) ∈
        closedRegion ({(2, 2)} : Finset (ZMod 3 × ZMod 3)) := by
  have h3 : ((3 : ℝ) : AddCircle ((3 : ℕ) : ℝ)) = ((0 : ℝ) : AddCircle ((3 : ℕ) : ℝ)) := by
    simp
  have hv : ((2 : ZMod 3).val : ℝ) = 2 := by rw [show (2 : ZMod 3).val = 2 from rfl]; norm_num
  constructor
  · refine Set.mem_iUnion₂.2 ⟨(2, 2), Finset.mem_singleton_self _, ((3 : ℝ), (3 : ℝ)), ?_,
      Prod.ext h3 h3⟩
    simp [hv]
    norm_num
  · refine Set.mem_iUnion₂.2 ⟨(2, 2), Finset.mem_singleton_self _, ((5 / 2 : ℝ), (3 : ℝ)), ?_,
      rfl⟩
    simp [hv]
    norm_num

/-- The closed square of a face holds its two lower corners but not the middle of the face two
steps to its left. -/
theorem closedRegion_one :
    (((1 : ℝ) : AddCircle ((4 : ℕ) : ℝ)), ((1 : ℝ) : AddCircle ((4 : ℕ) : ℝ))) ∈
        closedRegion ({(1, 1)} : Finset (ZMod 4 × ZMod 4)) ∧
      (((2 : ℝ) : AddCircle ((4 : ℕ) : ℝ)), ((1 : ℝ) : AddCircle ((4 : ℕ) : ℝ))) ∈
        closedRegion ({(1, 1)} : Finset (ZMod 4 × ZMod 4)) ∧
      (((1 / 2 : ℝ) : AddCircle ((4 : ℕ) : ℝ)), ((3 / 2 : ℝ) : AddCircle ((4 : ℕ) : ℝ))) ∉
        closedRegion ({(1, 1)} : Finset (ZMod 4 × ZMod 4)) := by
  have hv : ((1 : ZMod 4).val : ℝ) = 1 := by rw [show (1 : ZMod 4).val = 1 from rfl]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine Set.mem_iUnion₂.2 ⟨(1, 1), Finset.mem_singleton_self _, ((1 : ℝ), (1 : ℝ)), ?_, rfl⟩
    simp [hv]
  · refine Set.mem_iUnion₂.2 ⟨(1, 1), Finset.mem_singleton_self _, ((2 : ℝ), (1 : ℝ)), ?_, rfl⟩
    simp [hv]
    norm_num
  · have : Fact (0 < ((4 : ℕ) : ℝ)) := ⟨by norm_num⟩
    intro h
    simp only [closedRegion, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_image,
      Set.mem_prod, Set.mem_Icc, hv, Prod.exists, Prod.map_apply, Prod.mk.injEq] at h
    obtain ⟨s, t, ⟨⟨hs, hs'⟩, -⟩, he, -⟩ := h
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      ⟨by linarith, by push_cast; linarith⟩ ⟨by norm_num, by norm_num⟩).1 he
    linarith

/-- The first coordinate of a face is the horizontal one: the square of the face `(1, 0)` holds the
middle of that face, and not the middle of the face `(0, 1)`. -/
theorem closedRegion_horizontal :
    (((3 / 2 : ℝ) : AddCircle ((3 : ℕ) : ℝ)), ((1 / 2 : ℝ) : AddCircle ((3 : ℕ) : ℝ))) ∈
        closedRegion ({(1, 0)} : Finset (ZMod 3 × ZMod 3)) ∧
      (((1 / 2 : ℝ) : AddCircle ((3 : ℕ) : ℝ)), ((3 / 2 : ℝ) : AddCircle ((3 : ℕ) : ℝ))) ∉
        closedRegion ({(1, 0)} : Finset (ZMod 3 × ZMod 3)) := by
  have hv : ((1 : ZMod 3).val : ℝ) = 1 := by rw [show (1 : ZMod 3).val = 1 from rfl]; norm_num
  constructor
  · refine Set.mem_iUnion₂.2 ⟨(1, 0), Finset.mem_singleton_self _, ((3 / 2 : ℝ), (1 / 2 : ℝ)), ?_,
      rfl⟩
    simp [hv]
    norm_num
  · have : Fact (0 < ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩
    intro h
    simp only [closedRegion, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_image,
      Set.mem_prod, Set.mem_Icc, hv, Prod.exists, Prod.map_apply, Prod.mk.injEq] at h
    obtain ⟨s, t, ⟨⟨hs, hs'⟩, -⟩, he, -⟩ := h
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      ⟨by linarith, by push_cast; linarith⟩ ⟨by norm_num, by norm_num⟩).1 he
    linarith

/-- The middle of the edge that closes up round the torus outside a rectangle of width `L - 1`
is outside the part of the torus that the rectangle covers. -/
theorem closedRegion_width_sub_one :
    (((5 / 2 : ℝ) : AddCircle ((3 : ℕ) : ℝ)), ((0 : ℝ) : AddCircle ((3 : ℕ) : ℝ))) ∉
      closedRegion (rectangleFaces ((0, 0) : ZMod 3 × ZMod 3) 2 1) := by
  have : Fact (0 < ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩
  rw [show rectangleFaces ((0, 0) : ZMod 3 × ZMod 3) 2 1 = {(0, 0), (1, 0)} by decide]
  intro h
  simp only [closedRegion, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists, Prod.map_apply, Prod.mk.injEq] at h
  obtain ⟨n, m, hn, s, t, ⟨⟨hs, hs'⟩, -⟩, he, -⟩ := h
  have hn : (n.val : ℝ) ≤ 1 := by
    rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [ZMod.val_zero]; norm_num
    · rw [show (1 : ZMod 3).val = 1 from rfl]; norm_num
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
    ⟨le_trans (Nat.cast_nonneg _) hs, by push_cast; linarith⟩ ⟨by norm_num, by norm_num⟩).1 he
  linarith

/-- A point inside the square of a face is covered exactly when the face is in the set: the square
of a face covers the whole face and reaches into no other. -/
theorem mem_closedRegion_iff (S : Finset (ZMod L × ZMod L)) (x y : ZMod L) {s t : ℝ}
    (hs : s ∈ Set.Ioo (x.val : ℝ) (x.val + 1)) (ht : t ∈ Set.Ioo (y.val : ℝ) (y.val + 1)) :
    ((s : AddCircle (L : ℝ)), (t : AddCircle (L : ℝ))) ∈ closedRegion S ↔ (x, y) ∈ S := by
  have key : ∀ (a x : ZMod L) (r s : ℝ), r ∈ Set.Icc (a.val : ℝ) (a.val + 1) →
      s ∈ Set.Ioo (x.val : ℝ) (x.val + 1) →
      (r : AddCircle (L : ℝ)) = (s : AddCircle (L : ℝ)) → a = x := by
    intro a x r s hr hs h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (L : ℝ)).1
      ((AddCircle.coe_sub _ _ _).trans (sub_eq_zero.2 h))
    have ha : (a.val : ℝ) + 1 ≤ L := by exact_mod_cast a.val_lt
    have hx : (x.val : ℝ) + 1 ≤ L := by exact_mod_cast x.val_lt
    have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
    have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have hx0 : (0 : ℝ) ≤ x.val := Nat.cast_nonneg _
    obtain ⟨hr₁, hr₂⟩ := hr
    obtain ⟨hs₁, hs₂⟩ := hs
    rw [zsmul_eq_mul] at hn
    have h₁ : n < 1 := by
      have : (n : ℝ) * L < 1 * L := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right this hL.le
    have h₂ : -1 < n := by
      have : ((-1 : ℤ) : ℝ) * L < n * L := by push_cast; linarith
      exact_mod_cast lt_of_mul_lt_mul_right this hL.le
    obtain rfl : n = 0 := by omega
    rw [Int.cast_zero, zero_mul] at hn
    have h₃ : a.val < x.val + 1 := by
      exact_mod_cast (by linarith : (a.val : ℝ) < x.val + 1)
    have h₄ : x.val < a.val + 1 := by
      exact_mod_cast (by linarith : (x.val : ℝ) < a.val + 1)
    exact ZMod.val_injective L (by omega)
  constructor
  · intro h
    obtain ⟨p, hp, ⟨r, q⟩, ⟨hr, hq⟩, he⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
    rwa [← key _ _ _ _ hr hs h₁, ← key _ _ _ _ hq ht h₂]
  · exact fun h => Set.mem_iUnion₂.2
      ⟨(x, y), h, (s, t), ⟨Set.Ioo_subset_Icc_self hs, Set.Ioo_subset_Icc_self ht⟩, rfl⟩

/-- The middle of a face is covered exactly when the face is in the set. -/
theorem centre_mem_closedRegion_iff (S : Finset (ZMod L × ZMod L)) (x y : ZMod L) :
    (((x.val + 1 / 2 : ℝ) : AddCircle (L : ℝ)), ((y.val + 1 / 2 : ℝ) : AddCircle (L : ℝ))) ∈
      closedRegion S ↔ (x, y) ∈ S :=
  mem_closedRegion_iff S x y ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

end ToricCode.RegionTest
