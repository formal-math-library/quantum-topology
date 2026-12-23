/-
Tests for the edges that a normal disc crosses.
-/
import Canon.Published3.NormalSurface.CrossedEdges
import Mathlib.Tactic

/-!
# Tests for the edges crossed by a normal disc

* The triangle at the corner `2` crosses the three edges at this corner, and the quadrilateral that
  separates the corners `0`, `2` from `1`, `3` crosses the four edges between them.
* A triangle crosses three edges and a quadrilateral four.
* A flat disc, the zero set of a linear form in the barycentric coordinates that is negative at the
  corners on the marked side and positive at the others, meets the inside of an edge exactly if it
  is one of the crossed edges, in one direction or the other.
-/

namespace Published3.CrossedEdgesSanity

/-- The triangle at the corner `2`. -/
theorem crossedEdges_two : crossedEdges 2 = {(2, 0), (2, 1), (2, 3)} := by
  decide

/-- The quadrilateral that separates the corners `0` and `2` from `1` and `3`. -/
theorem crossedEdges_five : crossedEdges 5 = {(0, 1), (0, 3), (2, 1), (2, 3)} := by
  decide

/-- A triangle crosses three edges and a quadrilateral four. -/
theorem card_crossedEdges (k : Fin 7) : (crossedEdges k).card = if k < 4 then 3 else 4 := by
  decide +revert

/-- A flat disc of type `k` meets the inside of the edge from `a` to `b` exactly if this is one of
the crossed edges, in one direction or the other. -/
theorem mem_crossedEdges_iff (k : Fin 7) {c : Fin 4 → ℝ}
    (hc : ∀ i : Fin 4, if i.val ∈ NormalSurface.cutRanks k then c i < 0 else 0 < c i)
    (a b : Fin 4) :
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * c a + t * c b = 0) ↔
      (a, b) ∈ crossedEdges k ∨ (b, a) ∈ crossedEdges k := by
  have ha := hc a
  have hb := hc b
  simp only [crossedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs at ha hb with h1 h2 h3 <;> simp only [*, not_true_eq_false, and_false, and_true,
    not_false_eq_true, or_false, false_or, or_self, iff_false, iff_true, not_exists, not_and]
  · intro t ht
    nlinarith [ht.1, ht.2]
  · have h : 0 < c b - c a := by linarith
    refine ⟨-c a / (c b - c a), ⟨div_pos (neg_pos.2 ha) h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
    field_simp
    ring
  · have h : 0 < c a - c b := by linarith
    refine ⟨c a / (c a - c b), ⟨div_pos ha h, (div_lt_one h).2 (by linarith)⟩, ?_⟩
    field_simp
    ring
  · intro t ht
    nlinarith [ht.1, ht.2]

end Published3.CrossedEdgesSanity
