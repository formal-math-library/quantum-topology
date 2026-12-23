/-
Tests for triangle moves of polygonal knots.
-/
import Canon.Knot.Polygonal
import Canon.Lemmas.Knot.ClosedPolygon
import Canon.Published.PolygonalKnot.TriangleMove
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Join

/-!
# Tests for triangle moves

* A triangle outside a half-space that contains the knot is free on an edge in the boundary of the
  half-space.  In the plane a triangle becomes a square in this way; a triangle that contains the
  third corner is not free.
* A triangle move turns polygonal knots into polygonal knots, it changes the set, and it can be
  undone: the two new edges are replaced by the old one.
* A triangle with a corner on the opposite edge is not free, and nothing can be pushed in the whole
  space.
-/

namespace Published.PolygonalKnot.TriangleMoveSanity

open Set AffineMap Knot

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Free triangles -/

/-- If a set lies in a half-space and an edge of it lies in the boundary of the half-space, then
every triangle on this edge whose third corner is outside the half-space is free. -/
theorem isFreeTriangle_of_halfSpace {K : Set E} {A B C : E} (f : E →ₗ[ℝ] ℝ) {c : ℝ}
    (hK : ∀ x ∈ K, f x ≤ c) (hAB : segment ℝ A B ⊆ K) (hA : f A = c) (hB : f B = c) (hne : A ≠ B)
    (hC : c < f C) : IsFreeTriangle K A B C := by
  refine ⟨fun h => ?_, Subset.antisymm ?_ fun x hx =>
    ⟨segment_subset_convexHull (by simp) (by simp) hx, hAB hx⟩⟩
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv B (by simp)
    obtain ⟨s, hs⟩ := hv C (by simp)
    have h1 : r * f v = 0 := by
      have := congrArg f hr
      simp only [vadd_eq_add, map_add, map_smul, smul_eq_mul, hA, hB] at this
      linarith
    have h2 := congrArg f hs
    simp only [vadd_eq_add, map_add, map_smul, smul_eq_mul, hA] at h2
    rcases mul_eq_zero.1 h1 with rfl | h3
    · exact hne (by simpa using hr.symm)
    · rw [h3, mul_zero, zero_add] at h2
      exact hC.ne' h2
  · rintro x ⟨hx, hx'⟩
    rw [insert_comm, pair_comm, insert_comm, convexHull_insert (by simp), convexHull_pair,
      mem_convexJoin] at hx
    obtain ⟨w, rfl, y, hy, s, t, hs, ht, hst, rfl⟩ := hx
    have hy' : f y = c := by
      obtain ⟨a, b, -, -, hab, rfl⟩ := hy
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hA, hB, ← add_mul, hab, one_mul]
    have h1 := hK _ hx'
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy'] at h1
    have h2 : s = 0 := by
      by_contra h0
      have h3 := mul_lt_mul_of_pos_left hC (hs.lt_of_ne' h0)
      have h4 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      linarith
    obtain rfl : t = 1 := by linarith
    simpa [h2, segment_symm ℝ A] using hy

/-- A triangle whose third corner lies on the edge is not free. -/
theorem not_isFreeTriangle_of_mem_segment {K : Set E} {A B C : E} (hC : C ∈ segment ℝ A B) :
    ¬ IsFreeTriangle K A B C := by
  intro h
  have h1 := (mem_segment_iff_wbtw.1 hC).collinear
  rw [pair_comm] at h1
  exact h.1 h1

/-- The third corner of a free triangle is no point of the set. -/
theorem apex_notMem {K : Set E} {A B C : E} (h : IsFreeTriangle K A B C) : C ∉ K := fun hC =>
  not_isFreeTriangle_of_mem_segment (h.2.le ⟨subset_convexHull ℝ _ (by simp), hC⟩) h

/-! ### Pushing an edge -/

/-- Two sides of a triangle meet only in the common corner. -/
theorem eq_zero_of_lineMap_eq {A B C : E} (h : ¬ Collinear ℝ {A, B, C}) {s t : ℝ}
    (hst : lineMap A C s = lineMap A B t) : s = 0 := by
  by_contra hs
  refine h ((collinear_iff_of_mem (p₀ := A) (by simp)).2 ⟨B - A, ?_⟩)
  rintro p (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨s⁻¹ * t, ?_⟩
    rw [lineMap_apply_module', lineMap_apply_module'] at hst
    have h₁ : s • (p - A) = t • (B - A) := add_right_cancel hst
    rw [mul_smul, ← h₁, inv_smul_smul₀ hs]
    simp

/-- Pushing the last edge of a polygonal knot across a free triangle gives a polygonal knot, with
one more vertex. -/
theorem isPolygonal_pushEdge {n : ℕ} {v : Fin (n + 1) → E} {C : E}
    (hv : InjOn (polygonPath v) (univ ×ˢ Ico 0 1))
    (h : IsFreeTriangle (polygonPath v '' (univ ×ˢ Ico 0 1)) (v (Fin.last n)) (v 0) C) :
    IsPolygonal (pushEdge (polygonPath v '' (univ ×ˢ Ico 0 1)) (v (Fin.last n)) (v 0) C) := by
  obtain ⟨hC, hK⟩ := h
  set A := v (Fin.last n) with hA
  set B := v 0 with hB
  set w : Fin (n + 1 + 1) → E := Fin.snoc v C with hw
  have w₁ : ∀ (j : Fin n) (s : ℝ),
      polygonPath w (j.castSucc.castSucc, s) = polygonPath v (j.castSucc, s) := fun j s => by
    have h₁ : w (j.castSucc.castSucc + 1) = v (j.castSucc + 1) := by
      rw [Fin.coeSucc_eq_succ, Fin.coeSucc_eq_succ, Fin.succ_castSucc]
      exact Fin.snoc_castSucc _ _ _
    simp only [polygonPath, h₁]
    rw [show w j.castSucc.castSucc = v j.castSucc from Fin.snoc_castSucc _ _ _]
  have w₂ : ∀ s : ℝ, polygonPath w ((Fin.last n).castSucc, s) = lineMap A C s := fun s => by
    have h₁ : w ((Fin.last n).castSucc + 1) = C := by
      rw [Fin.coeSucc_eq_succ, Fin.succ_last]
      exact Fin.snoc_last _ _
    simp only [polygonPath, h₁]
    rw [show w (Fin.last n).castSucc = v (Fin.last n) from Fin.snoc_castSucc _ _ _]
  have w₃ : ∀ s : ℝ, polygonPath w (Fin.last (n + 1), s) = lineMap C B s := fun s => by
    have h₁ : w (Fin.last (n + 1) + 1) = B := by
      rw [Fin.last_add_one]
      exact Fin.snoc_castSucc (α := fun _ => E) C v 0
    simp only [polygonPath, h₁]
    rw [show w (Fin.last (n + 1)) = C from Fin.snoc_last _ _]
  have v₁ : ∀ s : ℝ, polygonPath v (Fin.last n, s) = lineMap A B s := fun s => by
    simp only [polygonPath, Fin.last_add_one, hA, hB]
  have v₂ : polygonPath v (0, 0) = B := by simp [polygonPath, hB]
  -- the points of the knot in the triangle
  have key : ∀ (j : Fin n) {s : ℝ}, s ∈ Ico (0 : ℝ) 1 →
      polygonPath v (j.castSucc, s) ∈ convexHull ℝ {A, B, C} →
        polygonPath v (j.castSucc, s) = B := fun j s hs hj => by
    have h₁ : polygonPath v (j.castSucc, s) ∈ segment ℝ A B := by
      rw [← hK]
      exact ⟨hj, ⟨(j.castSucc, s), ⟨mem_univ _, hs⟩, rfl⟩⟩
    rw [segment_eq_image_lineMap] at h₁
    obtain ⟨r, hr, h₂⟩ := h₁
    rcases hr.2.lt_or_eq with hr₁ | rfl
    · rw [← v₁] at h₂
      have h₃ := hv ⟨mem_univ _, hr.1, hr₁⟩ ⟨mem_univ _, hs⟩ h₂
      exact absurd (congrArg Prod.fst h₃).symm (Fin.castSucc_lt_last j).ne
    · rw [← h₂, lineMap_apply_one]
  have hull : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 →
      lineMap A C t ∈ convexHull ℝ {A, B, C} ∧ lineMap C B t ∈ convexHull ℝ {A, B, C} :=
    fun {t} ht => by
      have h₁ : ∀ {P Q : E}, P ∈ ({A, B, C} : Set E) → Q ∈ ({A, B, C} : Set E) →
          lineMap P Q t ∈ convexHull ℝ {A, B, C} := fun hP hQ =>
        segment_subset_convexHull hP hQ (by
          rw [segment_eq_image_lineMap]
          exact ⟨t, Ico_subset_Icc_self ht, rfl⟩)
      exact ⟨h₁ (by simp) (by simp), h₁ (by simp) (by simp)⟩
  have hAC : A ≠ C := fun h => hC (by simp [← h, Set.pair_comm B A, collinear_pair])
  have hBC : C ≠ B := fun h => hC (by simp [h, collinear_pair])
  have f₁ : ∀ (j : Fin n) {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
      polygonPath v (j.castSucc, s) ≠ lineMap A C t := fun j s t hs ht h => by
    have h₁ := key j hs (h ▸ (hull ht).1)
    have h₂ : lineMap A C t = lineMap A B (1 : ℝ) := by rw [← h, h₁, lineMap_apply_one]
    have h₃ := eq_zero_of_lineMap_eq hC h₂
    rw [h₃, lineMap_apply_zero, lineMap_apply_one] at h₂
    exact hC (by simp [h₂, collinear_pair])
  have f₂ : ∀ (j : Fin n) {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
      polygonPath v (j.castSucc, s) ≠ lineMap C B t := fun j s t hs ht h => by
    have h₁ := key j hs (h ▸ (hull ht).2)
    rw [h₁, eq_comm, lineMap_eq_right_iff] at h
    exact h.elim hBC fun h => ht.2.ne h
  have f₃ : ∀ {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → lineMap A C s ≠ lineMap C B t := fun {s t} hs h => by
    have h₁ : ¬ Collinear ℝ {C, B, A} := by
      rwa [Set.insert_comm, Set.pair_comm C A, Set.insert_comm] 
    rw [← lineMap_apply_one_sub] at h
    have h₂ := eq_zero_of_lineMap_eq h₁ h
    exact hs.2.ne (by linarith)
  refine ⟨n + 1, w, ?_, ?_⟩
  · rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ ⟨-, ht⟩ h
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last =>
        rw [w₃, w₃] at h
        rw [lineMap_injective ℝ hBC h]
      | cast j => induction j using Fin.lastCases with
        | last =>
          rw [w₃, w₂] at h
          exact absurd h.symm (f₃ ht)
        | cast j =>
          rw [w₃, w₁] at h
          exact absurd h.symm (f₂ j ht hs)
    | cast i => induction i using Fin.lastCases with
      | last => induction j using Fin.lastCases with
        | last =>
          rw [w₂, w₃] at h
          exact absurd h (f₃ hs)
        | cast j => induction j using Fin.lastCases with
          | last =>
            rw [w₂, w₂] at h
            rw [lineMap_injective ℝ hAC h]
          | cast j =>
            rw [w₂, w₁] at h
            exact absurd h.symm (f₁ j ht hs)
      | cast i => induction j using Fin.lastCases with
        | last =>
          rw [w₁, w₃] at h
          exact absurd h (f₂ i hs ht)
        | cast j => induction j using Fin.lastCases with
          | last =>
            rw [w₁, w₂] at h
            exact absurd h (f₁ i hs ht)
          | cast j =>
            rw [w₁, w₁] at h
            have h₁ := hv ⟨mem_univ _, hs⟩ ⟨mem_univ _, ht⟩ h
            rw [Prod.mk.injEq] at h₁ ⊢
            exact ⟨congrArg Fin.castSucc h₁.1, h₁.2⟩
  · ext x
    constructor
    · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      induction i using Fin.lastCases with
      | last =>
        refine Or.inr (Or.inr ?_)
        rw [w₃, segment_eq_image_lineMap]
        exact ⟨s, Ico_subset_Icc_self hs, rfl⟩
      | cast i => induction i using Fin.lastCases with
        | last =>
          refine Or.inr (Or.inl ?_)
          rw [w₂, segment_eq_image_lineMap]
          exact ⟨s, Ico_subset_Icc_self hs, rfl⟩
        | cast i =>
          rw [w₁]
          by_cases h : polygonPath v (i.castSucc, s) ∈ segment ℝ A B
          · refine Or.inr (Or.inr ?_)
            rw [key i hs (segment_subset_convexHull (by simp) (by simp) h)]
            exact right_mem_segment ℝ C B
          · exact Or.inl ⟨⟨(i.castSucc, s), ⟨mem_univ _, hs⟩, rfl⟩, h⟩
    · rintro (⟨⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩, h⟩ | h | h)
      · induction i using Fin.lastCases with
        | last =>
          refine absurd ?_ h
          rw [v₁, segment_eq_image_lineMap]
          exact ⟨s, Ico_subset_Icc_self hs, rfl⟩
        | cast i => exact ⟨(i.castSucc.castSucc, s), ⟨mem_univ _, hs⟩, w₁ i s⟩
      · rw [segment_eq_image_lineMap] at h
        obtain ⟨t, ht, rfl⟩ := h
        rcases ht.2.lt_or_eq with ht₁ | rfl
        · exact ⟨((Fin.last n).castSucc, t), ⟨mem_univ _, ht.1, ht₁⟩, w₂ t⟩
        · refine ⟨(Fin.last (n + 1), 0), ⟨mem_univ _, by simp⟩, ?_⟩
          rw [w₃, lineMap_apply_zero, lineMap_apply_one]
      · rw [segment_eq_image_lineMap] at h
        obtain ⟨t, ht, rfl⟩ := h
        rcases ht.2.lt_or_eq with ht₁ | rfl
        · exact ⟨(Fin.last (n + 1), t), ⟨mem_univ _, ht.1, ht₁⟩, w₃ t⟩
        · refine ⟨(0, 0), ⟨mem_univ _, by simp⟩, ?_⟩
          rw [lineMap_apply_one]
          simp only [polygonPath, lineMap_apply_zero]
          exact Fin.snoc_castSucc (α := fun _ => E) C v 0

/-- If `K` is made of the edge from `A` to `B` and of a part `L` that meets this edge only in its
end points, then the new set is made of `L` and of the two new edges. -/
theorem pushEdge_union {L : Set E} {A B : E} (h : L ∩ segment ℝ A B ⊆ {A, B}) (C : E) :
    pushEdge (L ∪ segment ℝ A B) A B C = L ∪ (segment ℝ A C ∪ segment ℝ C B) := by
  ext x
  constructor
  · rintro (⟨h₁ | h₁, h₂⟩ | h₁)
    · exact Or.inl h₁
    · exact absurd h₁ h₂
    · exact Or.inr h₁
  · rintro (h₁ | h₁)
    · by_cases h₂ : x ∈ segment ℝ A B
      · rcases h ⟨h₁, h₂⟩ with rfl | rfl
        · exact Or.inr (Or.inl (left_mem_segment ℝ _ _))
        · exact Or.inr (Or.inr (right_mem_segment ℝ _ _))
      · exact Or.inl ⟨Or.inl h₁, h₂⟩
    · exact Or.inr h₁

/-! ### The triangle in the plane with the corners `(2, 0)`, `(1, -1)`, `(0, 0)` -/

/-- The triangle with the corners `(0, 0)`, `(2, 0)`, `(1, 1)` is free on the upper side. -/
theorem isFreeTriangle_above :
    IsFreeTriangle
      (segment ℝ ((2, 0) : ℝ × ℝ) (1, -1) ∪ segment ℝ (1, -1) (0, 0) ∪ segment ℝ (0, 0) (2, 0))
      (0, 0) (2, 0) (1, 1) := by
  refine isFreeTriangle_of_halfSpace (LinearMap.snd ℝ ℝ ℝ) (c := 0) ?_ subset_union_right rfl rfl
    (by simp) (by simp)
  rintro x ((hx | hx) | hx) <;> obtain ⟨a, b, ha, hb, -, rfl⟩ := hx <;> simp [ha, hb]

/-- The triangle with the corners `(0, 0)`, `(2, 0)`, `(1, -2)` is not free on the upper side: the
third corner `(1, -1)` lies in it. -/
theorem not_isFreeTriangle_below :
    ¬ IsFreeTriangle
      (segment ℝ ((2, 0) : ℝ × ℝ) (1, -1) ∪ segment ℝ (1, -1) (0, 0) ∪ segment ℝ (0, 0) (2, 0))
      (0, 0) (2, 0) (1, -2) := by
  rintro ⟨-, h⟩
  have h1 : ((1, 0) : ℝ × ℝ) ∈ convexHull ℝ {((0, 0) : ℝ × ℝ), (2, 0), (1, -2)} :=
    segment_subset_convexHull (x := (0, 0)) (y := (2, 0)) (by simp) (by simp)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h2 : ((1, -1) : ℝ × ℝ) ∈ convexHull ℝ {((0, 0) : ℝ × ℝ), (2, 0), (1, -2)} :=
    (convex_convexHull ℝ _).segment_subset h1
      (subset_convexHull ℝ _ (a := ((1, -2) : ℝ × ℝ)) (by simp))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨a, b, -, -, -, h3⟩ := h.le ⟨h2, Or.inl (Or.inl (right_mem_segment ℝ _ _))⟩
  simpa using congrArg Prod.snd h3

/-- Pushing the upper side up to `(1, 1)` gives a square. -/
theorem isTriangleMove_square :
    IsTriangleMove
      (segment ℝ ((2, 0) : ℝ × ℝ) (1, -1) ∪ segment ℝ (1, -1) (0, 0) ∪ segment ℝ (0, 0) (2, 0))
      (segment ℝ ((2, 0) : ℝ × ℝ) (1, -1) ∪ segment ℝ (1, -1) (0, 0) ∪
        (segment ℝ (0, 0) (1, 1) ∪ segment ℝ (1, 1) (2, 0))) := by
  refine ⟨_, _, _, isFreeTriangle_above, (pushEdge_union ?_ _).symm⟩
  rintro x ⟨h, a, b, -, hb, hab, rfl⟩
  obtain ⟨c, d, hc, hd, hcd, h1⟩ | ⟨c, d, hc, hd, hcd, h1⟩ := h
  · simp [Prod.ext_iff] at h1 ⊢
    exact Or.inr (by linarith)
  · simp [Prod.ext_iff] at h1 ⊢
    exact Or.inl (by linarith)

/-- The triangle is a polygonal knot, and so is the square. -/
theorem isPolygonal_square :
    IsPolygonal
        (segment ℝ ((2, 0) : ℝ × ℝ) (1, -1) ∪ segment ℝ (1, -1) (0, 0) ∪ segment ℝ (0, 0) (2, 0)) ∧
      IsPolygonal (pushEdge
        (segment ℝ ((2, 0) : ℝ × ℝ) (1, -1) ∪ segment ℝ (1, -1) (0, 0) ∪ segment ℝ (0, 0) (2, 0))
        (0, 0) (2, 0) (1, 1)) := by
  have h₁ : InjOn (polygonPath ![((2, 0) : ℝ × ℝ), (1, -1), (0, 0)]) (univ ×ˢ Ico 0 1) := by
    refine closedPolygon_triangle_injOn_of_forall _ _ _ (fun x y h => ?_) _ fun _ _ => rfl
    simp [Prod.ext_iff] at h
    constructor <;> linarith
  have h₂ := closedPolygon_triangle_image ((2, 0) : ℝ × ℝ) (1, -1) (0, 0)
    (polygonPath ![(2, 0), (1, -1), (0, 0)]) fun _ _ => rfl
  refine ⟨⟨2, _, h₁, h₂⟩, ?_⟩
  rw [← h₂]
  refine isPolygonal_pushEdge h₁ ?_
  rw [h₂]
  exact isFreeTriangle_above

/-! ### Moves and their inverses -/

/-- An edge of a set that fills the triangle cannot be pushed: no triangle move starts at the set of
all points. -/
theorem not_isTriangleMove_univ (K : Set E) : ¬ IsTriangleMove univ K := by
  rintro ⟨A, B, C, h, -⟩
  exact apex_notMem h (mem_univ C)

/-- After a triangle move, the triangle meets the new set exactly in the two new edges, and
replacing them by the old edge gives the old set back. -/
theorem exists_pullEdge {K K' : Set E} (h : IsTriangleMove K K') :
    ∃ A B C : E, ¬ Collinear ℝ {A, B, C} ∧
      convexHull ℝ {A, B, C} ∩ K' = segment ℝ A C ∪ segment ℝ C B ∧
      K = K' \ (segment ℝ A C ∪ segment ℝ C B) ∪ segment ℝ A B := by
  obtain ⟨A, B, C, ⟨h₁, h₂⟩, rfl⟩ := h
  have h₃ : segment ℝ A C ∪ segment ℝ C B ⊆ convexHull ℝ {A, B, C} :=
    union_subset (segment_subset_convexHull (by simp) (by simp))
      (segment_subset_convexHull (by simp) (by simp))
  have h₄ : ∀ x ∈ K, x ∈ convexHull ℝ {A, B, C} → x ∈ segment ℝ A B := fun x hx hx' =>
    h₂ ▸ ⟨hx', hx⟩
  refine ⟨A, B, C, h₁, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨h₅, h₆ | h₆⟩
      · exact absurd (h₄ x h₆.1 h₅) h₆.2
      · exact h₆
    · exact fun h => ⟨h₃ h, Or.inr h⟩
  · ext x
    constructor
    · intro h
      by_cases h₅ : x ∈ segment ℝ A B
      · exact Or.inr h₅
      · exact Or.inl ⟨Or.inl ⟨h, h₅⟩, fun h₆ => h₅ (h₄ x h (h₃ h₆))⟩
    · rintro (⟨h₅ | h₅, h₆⟩ | h₅)
      · exact h₅.1
      · exact absurd h₅ h₆
      · exact (h₂.ge h₅).2

/-- A triangle move changes the set. -/
theorem not_isTriangleMove_self (K : Set E) : ¬ IsTriangleMove K K := by
  rintro ⟨A, B, C, h, h₃⟩
  exact apex_notMem h (h₃.ge (Or.inr (Or.inl (right_mem_segment ℝ _ _))))

end Published.PolygonalKnot.TriangleMoveSanity
