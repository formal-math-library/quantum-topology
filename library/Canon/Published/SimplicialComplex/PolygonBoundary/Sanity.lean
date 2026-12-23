import Canon.Published.SimplicialComplex.PolygonBoundary
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Mathlib.Data.Set.Card

/-!
# Tests for boundaries of polygons

Any three or more distinct corners, in a cyclic order, are the corners of exactly one polygon, and
its boundary is the image of the model polygon on `ZMod n`. The list of corners may be started at
any corner and read backwards. The boundary of an `n`-gon has `n` vertices, and each corner is
joined by edges to its two neighbours only. The complexes that are boundaries of polygons are
exactly the triangulated circles of `PreAbstractSimplicialComplex.IsCircle`. The boundaries of a
triangle and of a square are written out; for a square the cyclic order of the corners matters.
The boundary of a polygon is connected, and the full triangle is not the boundary of a polygon.
-/

namespace Published.SimplicialComplex

namespace PolygonBoundarySanity

open PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {n : ℕ}
  {v : ZMod n → V}

/-- The model polygon on `ZMod n`, moved to the corners `v i`, is the boundary of the polygon with
these corners. -/
theorem isPolygonBoundary_map_polygon (hn : 3 ≤ n) (hv : Function.Injective v) :
    IsPolygonBoundary ((polygon n).map v) v := by
  refine ⟨hn, hv, Set.ext fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl (Finset.image_singleton v i)⟩
    · exact ⟨i, Or.inr (by simp [Finset.image_insert])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨{i}, ⟨i, Or.inl rfl⟩, Finset.image_singleton v i⟩
    · exact ⟨{i, i + 1}, ⟨i, Or.inr rfl⟩, by simp [Finset.image_insert]⟩

/-- At least three distinct corners in a cyclic order are the corners of exactly one polygon. -/
theorem existsUnique_isPolygonBoundary (hn : 3 ≤ n) (hv : Function.Injective v) :
    ∃! K : PreAbstractSimplicialComplex V, IsPolygonBoundary K v :=
  ⟨_, isPolygonBoundary_map_polygon hn hv, fun _ h =>
    PreAbstractSimplicialComplex.ext (h.2.2.trans (isPolygonBoundary_map_polygon hn hv).2.2.symm)⟩

/-- There is no polygon with fewer than three corners. -/
theorem not_isNGonBoundary_of_lt (hn : n < 3) : ¬ IsNGonBoundary K n :=
  fun ⟨_, h⟩ => absurd h.1 (by omega)

/-- The corners may be listed from any of them on. -/
theorem isPolygonBoundary_rotate (h : IsPolygonBoundary K v) (k : ZMod n) :
    IsPolygonBoundary K fun i => v (i + k) := by
  refine ⟨h.1, h.2.1.comp (add_left_injective k), h.2.2.trans (Set.ext fun s => ⟨?_, ?_⟩)⟩
  · rintro ⟨i, hi⟩
    refine ⟨i - k, ?_⟩
    dsimp only
    rwa [show i - k + 1 + k = i + 1 by ring, sub_add_cancel]
  · rintro ⟨i, hi⟩
    refine ⟨i + k, ?_⟩
    dsimp only at hi
    rwa [show i + k + 1 = i + 1 + k by ring]

/-- The corners may be listed backwards. -/
theorem isPolygonBoundary_reverse (h : IsPolygonBoundary K v) :
    IsPolygonBoundary K fun i => v (-i) := by
  refine ⟨h.1, h.2.1.comp neg_injective, h.2.2.trans (Set.ext fun s => ⟨?_, ?_⟩)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨-i, Or.inl (by dsimp only; rw [neg_neg])⟩
    · refine ⟨-(i + 1), Or.inr ?_⟩
      dsimp only
      rw [neg_neg, show -(-(i + 1) + 1) = i by ring, Finset.pair_comm]
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨-i, Or.inl rfl⟩
    · refine ⟨-(i + 1), Or.inr ?_⟩
      dsimp only
      rw [show -(i + 1) + 1 = -i by ring, Finset.pair_comm]

/-- The vertices of the boundary are the corners. -/
theorem vertices_eq_range (h : IsPolygonBoundary K v) : K.vertices = Set.range v := by
  ext x
  change {x} ∈ K.faces ↔ _
  rw [h.2.2]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, (Finset.singleton_injective hi).symm⟩
    · have hx : v i ∈ ({x} : Finset V) := by rw [hi]; exact Finset.mem_insert_self _ _
      exact ⟨i, Finset.mem_singleton.1 hx⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Or.inl rfl⟩

/-- The boundary of an `n`-gon has `n` vertices. -/
theorem ncard_vertices (h : IsNGonBoundary K n) : K.vertices.ncard = n := by
  obtain ⟨v, hv⟩ := h
  rw [vertices_eq_range hv, ← Set.image_univ, Set.ncard_image_of_injective _ hv.2.1,
    Set.ncard_univ, Nat.card_zmod]

/-- The corner `v i` is joined by an edge to the corners `v (i + 1)` and `v (i - 1)` and to no
other vertex. -/
theorem pair_mem_faces_iff (h : IsPolygonBoundary K v) (i : ZMod n) (x : V) :
    x ≠ v i ∧ {v i, x} ∈ K.faces ↔ x = v (i + 1) ∨ x = v (i - 1) := by
  have hne : ∀ j : ZMod n, v (j + 1) ≠ v j := fun j hj => ZMod.add_one_ne_self h.1 j (h.2.1 hj)
  rw [h.2.2]
  constructor
  · rintro ⟨hx, j, hj | hj⟩
    · have := congrArg Finset.card hj
      rw [Finset.card_pair hx.symm, Finset.card_singleton] at this
      omega
    · have h1 : v i ∈ ({v j, v (j + 1)} : Finset V) := by rw [← hj]; simp
      have h2 : x ∈ ({v j, v (j + 1)} : Finset V) := by rw [← hj]; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h2.trans h1.symm) hx
      · exact Or.inl (by rw [h2, h.2.1 h1])
      · exact Or.inr (by rw [h2, h.2.1 h1, add_sub_cancel_right])
      · exact absurd (h2.trans h1.symm) hx
  · rintro (rfl | rfl)
    · exact ⟨hne i, i, Or.inr rfl⟩
    · refine ⟨fun hi => hne (i - 1) ?_, i - 1, Or.inr ?_⟩
      · rw [sub_add_cancel, hi]
      · rw [sub_add_cancel, Finset.pair_comm]

/-- A complex is the boundary of some polygon if and only if it is a triangulated circle. -/
theorem isCircle_iff_exists_isNGonBoundary : K.IsCircle ↔ ∃ n, IsNGonBoundary K n :=
  Iff.rfl

/-- A complex is the boundary of an `n`-gon if and only if it is a triangulated circle with `n`
vertices. -/
theorem isNGonBoundary_iff : IsNGonBoundary K n ↔ K.IsCircle ∧ K.vertices.ncard = n := by
  refine ⟨fun h => ⟨⟨n, h⟩, ncard_vertices h⟩, ?_⟩
  rintro ⟨⟨m, hm⟩, hn⟩
  obtain rfl : m = n := (ncard_vertices hm).symm.trans hn
  exact hm

/-- The boundary of the triangle on three points: all sets of one or two of them. -/
theorem isPolygonBoundary_triangle : IsPolygonBoundary (skeleton (ZMod 3) 1) id := by
  refine ⟨le_rfl, Function.injective_id, Set.ext fun s => ?_⟩
  change s.Nonempty ∧ s.card ≤ 1 + 1 ↔ ∃ i : ZMod 3, s = {i} ∨ s = {i, i + 1}
  revert s
  decide

/-- The model polygon on `ZMod 4` is the boundary of a square. -/
theorem isPolygonBoundary_polygon_four : IsPolygonBoundary (polygon 4) id :=
  ⟨by norm_num, Function.injective_id, rfl⟩

/-- The boundary of the square with the corners `0, 1, 2, 3` in this order has the edges `{0, 1}`,
`{1, 2}`, `{2, 3}` and `{0, 3}`. -/
theorem isPolygonBoundary_square_iff {K : PreAbstractSimplicialComplex (ZMod 4)} :
    IsPolygonBoundary K id ↔
      K.faces = {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3}} := by
  have h : {s : Finset (ZMod 4) | ∃ i : ZMod 4, s = {id i} ∨ s = {id i, id (i + 1)}} =
      {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3}} := by
    ext s
    change (∃ i : ZMod 4, s = {i} ∨ s = {i, i + 1}) ↔ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨
      s = {0, 1} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {0, 3}
    revert s
    decide
  rw [IsPolygonBoundary, h]
  exact ⟨fun hK => hK.2.2, fun hK => ⟨by norm_num, Function.injective_id, hK⟩⟩

/-- The cyclic order of the corners matters: the boundary of the square with the corners
`0, 1, 2, 3` in this order is not that of the square with the corners `0, 2, 1, 3`. -/
theorem not_isPolygonBoundary_swap {K : PreAbstractSimplicialComplex (ZMod 4)}
    (h : IsPolygonBoundary K id) : ¬ IsPolygonBoundary K (Equiv.swap (1 : ZMod 4) 2) := fun h' => by
  have h02 := (pair_mem_faces_iff h' 0 (Equiv.swap (1 : ZMod 4) 2 (0 + 1))).2 (Or.inl rfl)
  exact absurd ((pair_mem_faces_iff h 0 2).1 h02) (by decide)

/-- The boundary of a polygon is connected: a set that contains one of its vertices, and with each
vertex the neighbours of this vertex, contains all vertices. -/
theorem mem_of_forall_edge (h : IsNGonBoundary K n) (S : Set V) (h0 : ∃ x ∈ K.vertices, x ∈ S)
    (hS : ∀ x y : V, {x, y} ∈ K.faces → x ∈ S → y ∈ S) {x : V} (hx : x ∈ K.vertices) : x ∈ S :=
  (isNGonBoundary_iff.1 h).1.mem_of_forall_edge S h0 hS hx

/-- The full triangle is not the boundary of a polygon. -/
theorem not_isNGonBoundary_top : ¬ IsNGonBoundary (⊤ : PreAbstractSimplicialComplex (Fin 3)) n :=
  fun h => absurd ((isNGonBoundary_iff.1 h).1.card_le_two (t := Finset.univ) ⟨0, by simp⟩)
    (by decide)

end PolygonBoundarySanity

end Published.SimplicialComplex
