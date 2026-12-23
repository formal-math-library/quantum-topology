/-
Tests for subdivisions of simple closed polygons.
-/
import Canon.Published3.Knot.PolygonSubdivision
import Canon.Lemmas.Knot.ClosedPolygon

/-!
# Tests for subdivisions of polygons

* Every edge of a subdivision lies in an edge of the polygon; for two simple polygons with the same
  points this is the same as being a subdivision.
* A polygon and its subdivision are the same polygonal knot; the vertices of the subdivision are
  different, and at least as many as those of the polygon.
* A polygon is a subdivision of itself, and a subdivision of a subdivision is a subdivision.
* A new vertex on the last edge of a polygon gives a subdivision.
* Triangles: the midpoint of a side gives a subdivision with four vertices, of which the triangle is
  not a subdivision; the triangle run through in the other direction is a subdivision.
-/

namespace Published3.Knot.PolygonSubdivisionSanity

open Set _root_.Knot

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n m l : ℕ}

/-- If two points of a line are the points at `s ≠ t` from `a` to `b` and the points at `x`, `y`
from `c` to `d`, then all points of the first line are points of the second one. -/
theorem lineMap_eq_lineMap {a b c d : E} {s t x y : ℝ} (hst : s ≠ t)
    (hs : AffineMap.lineMap a b s = AffineMap.lineMap c d x)
    (ht : AffineMap.lineMap a b t = AffineMap.lineMap c d y) (z : ℝ) :
    AffineMap.lineMap a b z = AffineMap.lineMap c d (x + (z - s) * ((y - x) / (t - s))) := by
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.symm
  simp only [AffineMap.lineMap_apply_module'] at hs ht ⊢
  have h1 : (t - s) • (b - a) = (y - x) • (d - c) := by
    have h2 : t • (b - a) + a - (s • (b - a) + a) = y • (d - c) + c - (x • (d - c) + c) := by
      rw [hs, ht]
    simpa [sub_smul] using h2
  have h3 : b - a = ((y - x) / (t - s)) • (d - c) := by
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hts, one_smul]
  have h4 : z • (b - a) + a = (z - s) • (b - a) + (s • (b - a) + a) := by
    rw [sub_smul]
    abel
  rw [h4, hs, add_smul, mul_smul, ← h3]
  abel

/-- An interior point of an edge of a subdivision is no vertex of the polygon. -/
theorem lineMap_ne_vertex {v : Fin (n + 1) → E} {w : Fin (m + 1) → E} (h : IsSubdivision v w)
    (j : Fin (m + 1)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (i : Fin (n + 1)) :
    AffineMap.lineMap (w j) (w (j + 1)) s ≠ v i := by
  intro hv
  obtain ⟨l, hl⟩ := h.2.2.2 (mem_range_self i)
  have h1 : polygonPath w (j, s) = polygonPath w (l, 0) := by
    simp only [polygonPath, AffineMap.lineMap_apply_zero]
    exact hv.trans hl.symm
  have h2 := congrArg Prod.snd (h.2.1 (mk_mem_prod (mem_univ _) ⟨hs.1.le, hs.2⟩)
    (mk_mem_prod (mem_univ _) ⟨le_rfl, one_pos⟩) h1)
  exact hs.1.ne' h2

/-- **Every edge of a subdivision lies in an edge of the polygon.** -/
theorem exists_segment_subset {v : Fin (n + 1) → E} {w : Fin (m + 1) → E} (h : IsSubdivision v w)
    (j : Fin (m + 1)) :
    ∃ i, segment ℝ (w j) (w (j + 1)) ⊆ segment ℝ (v i) (v (i + 1)) := by
  have hex : ∀ s : Ioo (0 : ℝ) 1, ∃ p : Fin (n + 1) × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonPath v p = AffineMap.lineMap (w j) (w (j + 1)) (s : ℝ) := by
    rintro ⟨s, hs⟩
    have hmem : polygonPath w (j, s) ∈ polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) := by
      rw [← h.2.2.1]
      exact ⟨(j, s), mk_mem_prod (mem_univ _) ⟨hs.1.le, hs.2⟩, rfl⟩
    obtain ⟨p, ⟨-, hp⟩, hpw⟩ := hmem
    refine ⟨p, ⟨lt_of_le_of_ne hp.1 fun h0 => ?_, hp.2⟩, hpw⟩
    refine lineMap_ne_vertex h j hs p.1 ?_
    rw [← show polygonPath w (j, s) = AffineMap.lineMap (w j) (w (j + 1)) s from rfl, ← hpw,
      polygonPath, ← h0, AffineMap.lineMap_apply_zero]
  choose p hp hpw using hex
  have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite one_pos).to_subtype
  obtain ⟨s, t, hst, hpst⟩ := Finite.exists_ne_map_eq_of_infinite fun s => (p s).1
  have hs := hpw s
  have ht := hpw t
  simp only [polygonPath, ← hpst] at hs ht
  have key := lineMap_eq_lineMap (fun h0 => hst (Subtype.ext h0)) hs.symm ht.symm
  refine ⟨(p s).1, ?_⟩
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨_, ?_, (key z).symm⟩
  set r := ((p t).2 - (p s).2) / ((t : ℝ) - s) with hr
  obtain ⟨hs0, hs1⟩ := s.2
  obtain ⟨ha0, ha1⟩ := hp s
  have hin : ∀ c : ℝ, 0 < c → c < 1 → (s : ℝ) + c * (z - s) ∈ Ioo (0 : ℝ) 1 := fun c hc0 hc1 =>
    ⟨by nlinarith [hz.1, mul_pos (sub_pos.2 hc1) hs0, mul_nonneg hc0.le hz.1],
      by nlinarith [hz.2, mul_pos (sub_pos.2 hc1) (sub_pos.2 hs1),
        mul_nonneg hc0.le (sub_nonneg.2 hz.2)]⟩
  constructor
  · by_contra hneg
    rw [not_le] at hneg
    have hpos : 0 < -((z - s) * r) := by linarith
    refine lineMap_ne_vertex h j (hin ((p s).2 / -((z - s) * r)) (div_pos ha0 hpos)
      ((div_lt_one hpos).2 (by linarith))) (p s).1 ?_
    rw [key, show (p s).2 + ((s : ℝ) + (p s).2 / -((z - s) * r) * (z - s) - s) * r = 0 by
      have h1 : (z - s) * r ≠ 0 := (neg_pos.1 hpos).ne
      have h2 : (p s).2 / -((z - s) * r) * ((z - s) * r) = -(p s).2 := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ h1]
      linear_combination h2, AffineMap.lineMap_apply_zero]
  · by_contra hneg
    rw [not_le] at hneg
    have hpos : 0 < (z - s) * r := by linarith
    refine lineMap_ne_vertex h j (hin ((1 - (p s).2) / ((z - s) * r)) (div_pos (by linarith) hpos)
      ((div_lt_one hpos).2 (by linarith))) ((p s).1 + 1) ?_
    rw [key, show (p s).2 + ((s : ℝ) + (1 - (p s).2) / ((z - s) * r) * (z - s) - s) * r = 1 by
      have h2 : (1 - (p s).2) / ((z - s) * r) * ((z - s) * r) = 1 - (p s).2 :=
        div_mul_cancel₀ _ hpos.ne'
      linear_combination h2, AffineMap.lineMap_apply_one]

/-- For two simple closed polygons with the same points, the second one is a subdivision of the
first exactly when each of its edges lies in an edge of the first. -/
theorem isSubdivision_iff_segment_subset {v : Fin (n + 1) → E} {w : Fin (m + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hw : InjOn (polygonPath w) (univ ×ˢ Ico (0 : ℝ) 1))
    (h : polygonPath w '' (univ ×ˢ Ico (0 : ℝ) 1) = polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)) :
    IsSubdivision v w ↔ ∀ j, ∃ i, segment ℝ (w j) (w (j + 1)) ⊆ segment ℝ (v i) (v (i + 1)) := by
  refine ⟨exists_segment_subset, fun H => ⟨hv, hw, h, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨⟨j, s⟩, ⟨-, hs⟩, hjs⟩ : v i ∈ polygonPath w '' (univ ×ˢ Ico (0 : ℝ) 1) := by
    rw [h]
    exact ⟨(i, 0), mk_mem_prod (mem_univ _) ⟨le_rfl, one_pos⟩, AffineMap.lineMap_apply_zero _ _⟩
  obtain ⟨l, hl⟩ := H j
  rw [segment_eq_image_lineMap ℝ (v l)] at hl
  obtain ⟨a, ha, haw⟩ := hl (left_mem_segment ℝ _ _)
  obtain ⟨b, hb, hbw⟩ := hl (right_mem_segment ℝ _ _)
  have hc : AffineMap.lineMap (v l) (v (l + 1)) ((1 - s) * a + s * b) = v i := by
    rw [← hjs, polygonPath, ← haw, ← hbw]
    simp only [AffineMap.lineMap_apply_module']
    module
  have hs0 : 0 < 1 - s := sub_pos.2 hs.2
  have h0 : 0 ≤ (1 - s) * a + s * b := add_nonneg (mul_nonneg hs0.le ha.1) (mul_nonneg hs.1 hb.1)
  refine ⟨j, ?_⟩
  rcases lt_or_ge ((1 - s) * a + s * b) 1 with h1 | h1
  · have h2 : polygonPath v (l, (1 - s) * a + s * b) = polygonPath v (i, 0) := by
      simpa [polygonPath] using hc
    have h3 : (1 - s) * a + s * b = 0 := congrArg Prod.snd (hv (mk_mem_prod (mem_univ _) ⟨h0, h1⟩)
      (mk_mem_prod (mem_univ _) ⟨le_rfl, one_pos⟩) h2)
    have h4 : a = 0 := by
      have := ha.1
      have := mul_nonneg hs.1 hb.1
      nlinarith
    rw [← hc, h3, ← haw, h4]
  · have h4 : a = 1 := by
      have := ha.2
      have := mul_le_mul_of_nonneg_left hb.2 hs.1
      nlinarith
    have h5 : (1 - s) * a + s * b = 1 := by
      have := mul_le_mul_of_nonneg_left ha.2 hs0.le
      have := mul_le_mul_of_nonneg_left hb.2 hs.1
      linarith
    rw [← hc, h5, ← haw, h4]

/-- A polygon and its subdivision are polygonal knots, and the same one. -/
theorem isPolygonal_of_isSubdivision {v : Fin (n + 1) → E} {w : Fin (m + 1) → E}
    (h : IsSubdivision v w) :
    IsPolygonal (⋃ i, segment ℝ (v i) (v (i + 1))) ∧
      ⋃ j, segment ℝ (w j) (w (j + 1)) = ⋃ i, segment ℝ (v i) (v (i + 1)) := by
  rw [← closedPolygon_image v (polygonPath v) fun _ _ => rfl,
    ← closedPolygon_image w (polygonPath w) fun _ _ => rfl]
  exact ⟨⟨n, v, h.1, rfl⟩, h.2.2.1⟩

/-- The vertices of a simple closed polygon are different. -/
theorem injective_vertices {v : Fin (n + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) : Function.Injective v := by
  intro i j hij
  have h1 : polygonPath v (i, 0) = polygonPath v (j, 0) := by simpa [polygonPath] using hij
  exact congrArg Prod.fst (hv (mk_mem_prod (mem_univ _) ⟨le_rfl, one_pos⟩)
    (mk_mem_prod (mem_univ _) ⟨le_rfl, one_pos⟩) h1)

/-- The vertices of a subdivision are different. -/
theorem injective_of_isSubdivision {v : Fin (n + 1) → E} {w : Fin (m + 1) → E}
    (h : IsSubdivision v w) : Function.Injective w :=
  injective_vertices h.2.1

/-- A subdivision has at least as many vertices as the polygon. -/
theorem card_le_of_isSubdivision {v : Fin (n + 1) → E} {w : Fin (m + 1) → E}
    (h : IsSubdivision v w) : n ≤ m := by
  choose f hf using fun i => h.2.2.2 (mem_range_self i)
  have hinj : Function.Injective f := fun i j hij =>
    injective_vertices h.1 (by rw [← hf i, ← hf j, hij])
  simpa using Fintype.card_le_of_injective f hinj

/-- Every simple closed polygon is a subdivision of itself. -/
theorem isSubdivision_refl {v : Fin (n + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) : IsSubdivision v v :=
  ⟨hv, hv, rfl, Subset.rfl⟩

/-- A subdivision of a subdivision is a subdivision. -/
theorem isSubdivision_trans {u : Fin (l + 1) → E} {v : Fin (n + 1) → E} {w : Fin (m + 1) → E}
    (h : IsSubdivision u v) (h' : IsSubdivision v w) : IsSubdivision u w :=
  ⟨h.1, h'.2.1, h'.2.2.1.trans h.2.2.1, h.2.2.2.trans h'.2.2.2⟩

/-- **A new vertex on the last edge** of a simple closed polygon gives a subdivision. -/
theorem isSubdivision_snoc {v : Fin (n + 1) → E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsSubdivision v
      (Fin.snoc (α := fun _ => E) v (AffineMap.lineMap (v (Fin.last n)) (v 0) t)) := by
  set w : Fin (n + 2) → E :=
    Fin.snoc (α := fun _ => E) v (AffineMap.lineMap (v (Fin.last n)) (v 0) t)
  have hsnoc : ∀ i : Fin (n + 1), w i.castSucc = v i := fun i => Fin.snoc_castSucc _ _ i
  have hlast : w (Fin.last (n + 1)) = AffineMap.lineMap (v (Fin.last n)) (v 0) t :=
    Fin.snoc_last _ _
  have h1 : ∀ (i : Fin n) (s : ℝ), polygonPath w (i.castSucc.castSucc, s) =
      polygonPath v (i.castSucc, s) := by
    intro i s
    simp only [polygonPath, hsnoc]
    rw [show i.castSucc.castSucc + 1 = (i.castSucc + 1).castSucc by
      ext; simp, hsnoc]
  have h2 : ∀ s : ℝ, polygonPath w ((Fin.last n).castSucc, s) =
      polygonPath v (Fin.last n, t * s) := by
    intro s
    simp only [polygonPath, hsnoc, Fin.last_add_one]
    rw [show (Fin.last n).castSucc + 1 = Fin.last (n + 1) by ext; simp, hlast]
    simp only [AffineMap.lineMap_apply_module']
    module
  have h3 : ∀ s : ℝ, polygonPath w (Fin.last (n + 1), s) =
      polygonPath v (Fin.last n, t + (1 - t) * s) := by
    intro s
    simp only [polygonPath, Fin.last_add_one, hlast]
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, hsnoc]
    simp only [AffineMap.lineMap_apply_module']
    module
  have hcases : ∀ j : Fin (n + 2), (∃ i : Fin n, j = i.castSucc.castSucc) ∨
      j = (Fin.last n).castSucc ∨ j = Fin.last (n + 1) := by
    intro j
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast i =>
      induction i using Fin.lastCases with
      | last => exact Or.inr (Or.inl rfl)
      | cast i => exact Or.inl ⟨i, rfl⟩
  have hm : ∀ (i : Fin (n + 1)) {s : ℝ}, s ∈ Ico (0 : ℝ) 1 →
      ((i, s) : Fin (n + 1) × ℝ) ∈ (univ : Set (Fin (n + 1))) ×ˢ Ico (0 : ℝ) 1 :=
    fun i s hs => mk_mem_prod (mem_univ i) hs
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  have m2 : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → t * s ∈ Ico (0 : ℝ) 1 := fun hs =>
    ⟨mul_nonneg ht.1.le hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
  have m3 : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → t + (1 - t) * s ∈ Ico (0 : ℝ) 1 := fun hs =>
    ⟨add_nonneg ht.1.le (mul_nonneg ht1.le hs.1), by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
  refine ⟨hv, ?_, ?_, ?_⟩
  · rintro ⟨j, s⟩ ⟨-, hs⟩ ⟨j', s'⟩ ⟨-, hs'⟩ h
    simp only at hs hs'
    rcases hcases j with ⟨i, rfl⟩ | rfl | rfl <;> rcases hcases j' with ⟨i', rfl⟩ | rfl | rfl
    · rw [h1, h1] at h
      have h4 := hv (hm _ hs) (hm _ hs') h
      simpa using h4
    · rw [h1, h2] at h
      have h4 := congrArg Prod.fst (hv (hm _ hs) (hm _ (m2 hs')) h)
      exact absurd h4 (Fin.castSucc_lt_last i).ne
    · rw [h1, h3] at h
      have h4 := congrArg Prod.fst (hv (hm _ hs) (hm _ (m3 hs')) h)
      exact absurd h4 (Fin.castSucc_lt_last i).ne
    · rw [h2, h1] at h
      have h4 := congrArg Prod.fst (hv (hm _ (m2 hs)) (hm _ hs') h)
      exact absurd h4 (Fin.castSucc_lt_last i').ne'
    · rw [h2, h2] at h
      have h4 : t * s = t * s' := congrArg Prod.snd (hv (hm _ (m2 hs)) (hm _ (m2 hs')) h)
      rw [mul_left_cancel₀ ht.1.ne' h4]
    · rw [h2, h3] at h
      have h4 : t * s = t + (1 - t) * s' :=
        congrArg Prod.snd (hv (hm _ (m2 hs)) (hm _ (m3 hs')) h)
      have := mul_nonneg ht1.le hs'.1
      exact absurd h4 (by nlinarith [ht.1, hs.2])
    · rw [h3, h1] at h
      have h4 := congrArg Prod.fst (hv (hm _ (m3 hs)) (hm _ hs') h)
      exact absurd h4 (Fin.castSucc_lt_last i').ne'
    · rw [h3, h2] at h
      have h4 : t + (1 - t) * s = t * s' :=
        congrArg Prod.snd (hv (hm _ (m3 hs)) (hm _ (m2 hs')) h)
      have := mul_nonneg ht1.le hs.1
      exact absurd h4 (by nlinarith [ht.1, hs'.2])
    · rw [h3, h3] at h
      have h4 : t + (1 - t) * s = t + (1 - t) * s' :=
        congrArg Prod.snd (hv (hm _ (m3 hs)) (hm _ (m3 hs')) h)
      rw [mul_left_cancel₀ ht1.ne' (add_left_cancel h4)]
  · ext x
    constructor
    · rintro ⟨⟨j, s⟩, ⟨-, hs⟩, rfl⟩
      rcases hcases j with ⟨i, rfl⟩ | rfl | rfl
      · exact ⟨_, hm _ hs, (h1 i s).symm⟩
      · exact ⟨_, hm _ (m2 hs), (h2 s).symm⟩
      · exact ⟨_, hm _ (m3 hs), (h3 s).symm⟩
    · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      simp only at hs
      induction i using Fin.lastCases with
      | cast i => exact ⟨(i.castSucc.castSucc, s), mk_mem_prod (mem_univ _) hs, h1 i s⟩
      | last =>
        rcases lt_or_ge s t with hst | hst
        · refine ⟨((Fin.last n).castSucc, s / t), mk_mem_prod (mem_univ _)
            ⟨div_nonneg hs.1 ht.1.le, (div_lt_one ht.1).2 hst⟩, ?_⟩
          rw [h2, mul_div_cancel₀ _ ht.1.ne']
        · refine ⟨(Fin.last (n + 1), (s - t) / (1 - t)), mk_mem_prod (mem_univ _)
            ⟨div_nonneg (sub_nonneg.2 hst) ht1.le, (div_lt_one ht1).2 (by linarith [hs.2])⟩, ?_⟩
          rw [h3, mul_div_cancel₀ _ ht1.ne', add_sub_cancel]
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, hsnoc i⟩

/-! ### Triangles -/

/-- **Example.** The midpoint of the last side of a triangle, as a fourth vertex, gives a
subdivision of the triangle. -/
theorem isSubdivision_triangle_midpoint {a b c : E} (h : AffineIndependent ℝ ![a, b, c]) :
    IsSubdivision ![a, b, c] ![a, b, c, midpoint ℝ c a] := by
  have h1 := isSubdivision_snoc
    (closedPolygon_triangle_injOn a b c h (polygonPath ![a, b, c]) fun _ _ => rfl)
    (t := 2⁻¹) ⟨by norm_num, by norm_num⟩
  convert h1 using 1
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · simp [Fin.snoc, midpoint]

/-- **Non-example.** A triangle is no subdivision of the quadrilateral that has one vertex more,
although both have the same points. -/
theorem not_isSubdivision_midpoint_triangle (a b c : E) :
    ¬ IsSubdivision ![a, b, c, midpoint ℝ c a] ![a, b, c] := fun h =>
  absurd (card_le_of_isSubdivision h) (by norm_num)

/-- **Example.** A triangle that is run through in the other direction is a subdivision of the
triangle: only the vertices matter, not their order. -/
theorem isSubdivision_triangle_swap {a b c : E} (h : AffineIndependent ℝ ![a, b, c]) :
    IsSubdivision ![a, b, c] ![a, c, b] := by
  have h' : AffineIndependent ℝ ![a, c, b] := by
    rw [affineIndependent_triangle_iff] at h ⊢
    exact fun x y hxy => (h y x (by rw [add_comm, hxy])).symm
  refine ⟨closedPolygon_triangle_injOn a b c h _ fun _ _ => rfl,
    closedPolygon_triangle_injOn a c b h' _ fun _ _ => rfl, ?_, ?_⟩
  · rw [closedPolygon_triangle_image a b c (polygonPath ![a, b, c]) fun _ _ => rfl,
      closedPolygon_triangle_image a c b (polygonPath ![a, c, b]) fun _ _ => rfl,
      segment_symm ℝ a c, segment_symm ℝ c b, segment_symm ℝ b a]
    ext x
    simp only [mem_union]
    tauto
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

/-- **Non-example.** A triangle with another third vertex is no subdivision of a triangle. -/
theorem eq_of_isSubdivision_triangle {a b c d : E} (h : IsSubdivision ![a, b, c] ![a, b, d]) :
    c = d := by
  have hne := injective_vertices h.1
  obtain ⟨i, hi⟩ := h.2.2.2 (mem_range_self (2 : Fin 3))
  fin_cases i
  · exact absurd (hne (a₁ := 0) (a₂ := 2) hi) (by decide)
  · exact absurd (hne (a₁ := 1) (a₂ := 2) hi) (by decide)
  · exact hi.symm

end Published3.Knot.PolygonSubdivisionSanity
