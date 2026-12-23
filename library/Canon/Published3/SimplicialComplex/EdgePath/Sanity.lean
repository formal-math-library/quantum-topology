import Canon.Lemmas.Links3.SimplicialComplex.OneSkeleton
import Canon.Published3.SimplicialComplex.EdgePath
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Tests for edge paths
-/

namespace Published3.SimplicialComplex

namespace EdgePathSanity

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {u v w : V} {p q : List V}

/-- Example. If `0`, `1` and `2` are joined by two edges only, then the way along both is an edge
path, and there is none that goes straight from `0` to `2`. -/
theorem isEdgePath_twoEdges {K : PreAbstractSimplicialComplex (Fin 3)}
    (hK : K.faces = {s | s.Nonempty ∧ ¬ (0 ∈ s ∧ 2 ∈ s)}) :
    IsEdgePath K 0 2 [0, 1, 2] ∧ ¬ IsEdgePath K 0 2 [0, 2] := by
  have h (i j : Fin 3) (hij : ¬ (0 ∈ ({i, j} : Finset (Fin 3)) ∧ 2 ∈ ({i, j} : Finset (Fin 3)))) :
      ∃ s ∈ K.faces, i ∈ s ∧ j ∈ s := ⟨{i, j}, hK ▸ ⟨by simp, hij⟩, by simp, by simp⟩
  refine ⟨⟨hK ▸ ⟨by simp, by simp⟩, rfl, rfl, .cons_cons (h 0 1 (by decide))
    (.cons_cons (h 1 2 (by decide)) (.singleton 2))⟩, fun h => ?_⟩
  obtain ⟨s, hs, h0, h2⟩ := (List.isChain_cons_cons.mp h.2.2.2).1
  rw [hK] at hs
  exact hs.2 ⟨h0, h2⟩

/-- Non-example. A path ends at one vertex only. -/
theorem not_isEdgePath_of_ne (h : IsEdgePath K u v p) (hvw : v ≠ w) : ¬ IsEdgePath K u w p :=
  fun h1 => hvw (Option.some.inj (h.2.2.1.symm.trans h1.2.2.1))

/-- An edge path runs through vertices of the complex. -/
theorem singleton_mem_of_mem (h : IsEdgePath K v w p) (hu : u ∈ p) : {u} ∈ K.faces := by
  obtain ⟨hv, h1, -, h2⟩ := h
  induction p generalizing v with
  | nil => simp at hu
  | cons x p ih =>
    obtain rfl : x = v := Option.some.inj h1
    obtain rfl | hu := List.mem_cons.mp hu
    · exact hv
    cases p with
    | nil => simp at hu
    | cons y p =>
      rw [List.isChain_cons_cons] at h2
      obtain ⟨s, hs, -, hy⟩ := h2.1
      exact ih hu ((K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hy) (by simp))
        rfl h2.2

/-- Example. The way around the boundary of a triangle is a closed edge path. -/
theorem isEdgePath_triangle {K : PreAbstractSimplicialComplex (Fin 3)}
    (hK : K.faces = {s | s.Nonempty ∧ s ≠ Finset.univ}) : IsEdgePath K 0 0 [0, 1, 2, 0] := by
  have h (i : Fin 3) : ∃ s ∈ K.faces, i ∈ s ∧ i + 1 ∈ s :=
    ⟨{i, i + 1}, by rw [hK]; revert i; decide, by simp, by simp⟩
  exact ⟨by rw [hK]; decide, rfl, rfl,
    .cons_cons (h 0) (.cons_cons (h 1) (.cons_cons (h 2) (.singleton 0)))⟩

/-- A closed edge path can be started at any of its vertices. -/
theorem rotate (h : IsEdgePath K v v (v :: w :: p)) : IsEdgePath K w w (w :: p ++ [w]) := by
  have hw := singleton_mem_of_mem h (u := w) (by simp)
  obtain ⟨-, -, h2, h1⟩ := h
  rw [List.isChain_cons_cons] at h1
  refine ⟨hw, rfl, List.getLast?_concat (l := w :: p), ?_⟩
  rw [List.isChain_append]
  refine ⟨h1.2, .singleton w, fun x hx y hy => ?_⟩
  rw [List.getLast?_cons_cons] at h2
  rw [h2, Option.mem_some_iff] at hx
  rw [List.head?_cons, Option.mem_some_iff] at hy
  exact hx ▸ hy ▸ h1.1

/-- The edge paths without a step that stays at its vertex are the walks of the one-skeleton. -/
theorem isEdgePath_iff_exists_walk (v w : K.vertices) :
    IsEdgePath K v w p ∧ p.IsChain (· ≠ ·) ↔
      ∃ q : (oneSkeleton K).Walk v w, q.support.map Subtype.val = p := by
  constructor
  · rintro ⟨h, h4⟩
    lift p to List K.vertices using fun _ => singleton_mem_of_mem h
    obtain ⟨-, h1, h2, h3⟩ := h
    rw [List.isChain_map] at h3 h4
    have hp : p ≠ [] := by rintro rfl; simp at h1
    have h5 : p.IsChain (oneSkeleton K).Adj := by
      clear h1 h2 hp
      induction h3 with
      | nil => exact .nil
      | singleton a => exact .singleton a
      | cons_cons h _ ih =>
        rw [List.isChain_cons_cons] at h4
        exact .cons_cons ⟨Subtype.coe_ne_coe.1 h4.1, h⟩ (ih h4.2)
    rw [List.head?_map, List.head?_eq_some_head hp] at h1
    rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil hp] at h2
    have h1' : p.head hp = v := Subtype.ext (Option.some.inj h1)
    have h2' : p.getLast hp = w := Subtype.ext (Option.some.inj h2)
    exact ⟨(SimpleGraph.Walk.ofSupport p hp h5).copy h1' h2', by simp⟩
  · rintro ⟨q, rfl⟩
    simp only [IsEdgePath, List.isChain_map]
    refine ⟨⟨v.2, ?_, ?_, q.isChain_adj_support.imp fun _ _ h => h.2⟩,
      q.isChain_adj_support.imp fun _ _ h => Subtype.coe_ne_coe.2 h.1⟩
    · rw [← q.cons_tail_support, List.map_cons, List.head?_cons]
    · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil q.support_ne_nil,
        q.getLast_support, Option.map_some]

/-- Two vertices are joined by an edge path exactly when they lie in one component. -/
theorem exists_isEdgePath_iff (v w : K.vertices) :
    (∃ p, IsEdgePath K v w p) ↔ (oneSkeleton K).Reachable v w := by
  constructor
  · rintro ⟨p, h⟩
    lift p to List K.vertices using fun _ => singleton_mem_of_mem h
    obtain ⟨-, h1, h2, h3⟩ := h
    rw [List.isChain_map] at h3
    rw [List.head?_map] at h1
    rw [List.getLast?_map] at h2
    induction h3 generalizing v with
    | nil => simp at h1
    | singleton a =>
      obtain rfl : a = v := Subtype.ext (Option.some.inj h1)
      obtain rfl : a = w := Subtype.ext (Option.some.inj h2)
      exact .refl a
    | @cons_cons a b l h _ ih =>
      obtain rfl : a = v := Subtype.ext (Option.some.inj h1)
      have h4 := ih b rfl (by simpa using h2)
      by_cases hab : a = b
      · exact hab ▸ h4
      · exact .trans (SimpleGraph.Adj.reachable ⟨hab, h⟩) h4
  · rintro ⟨q⟩
    exact ⟨_, ((isEdgePath_iff_exists_walk v w).mpr ⟨q, rfl⟩).1⟩

end EdgePathSanity

end Published3.SimplicialComplex
