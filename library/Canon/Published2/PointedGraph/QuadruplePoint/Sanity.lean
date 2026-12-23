import Canon.Lemmas.Links2.PointedGraph.Levels
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.IndexBelowFive
import Canon.Published2.PointedGraph.QuadruplePoint

/-!
# Tests for quadruple points with two univalent neighbours

The graph 3311 has such a point at depth `3`.  The graph 2221 branches at a quadruple point with a
single univalent neighbour, and the Haagerup graph at a triple point.
-/

namespace Published2.PointedGraph.QuadruplePointSanity

universe u

variable {V : Type u}

/-- Property. A finite graph whose depths are known: the condition becomes a count of vertices. -/
theorem iff_card [Fintype V] [DecidableEq V] {G : PointedGraph V} {l : V → ℕ} (h : IsLevel G l)
    (n : ℕ) : HasUnivalentQuadruplePoint G n ↔ 0 < n ∧
      (∀ k < n + 1, (Finset.univ.filter fun v => l v = k).card = 1) ∧
      (∀ v, l v ≤ n → G.adj v v = 0 ∧ ∀ w, G.adj v w ≤ 1) ∧
      (Finset.univ.filter fun v => l v = n + 1).card = 3 ∧
      2 ≤ (Finset.univ.filter fun v => l v = n + 1 ∧ ∀ w, G.adj v w ≠ 0 → l w = n).card := by
  have h0 (v : V) : (l v : ℕ∞) = n + 1 ↔ l v = n + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj]
  simp only [HasUnivalentQuadruplePoint, h.depth_eq, h0, Nat.cast_inj, Nat.cast_le,
    Fintype.existsUnique_iff_card_one, Nat.lt_succ_iff, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]

/-- Example. The graph 3311 has such a point at depth `3` and at no other depth. -/
theorem ghj3311_iff (n : ℕ) : HasUnivalentQuadruplePoint PointedGraph.ghj3311 n ↔ n = 3 := by
  have h : IsLevel PointedGraph.ghj3311 ![0, 1, 2, 3, 4, 5, 6, 4, 4] := ⟨rfl, by decide, by decide⟩
  rw [iff_card h]
  constructor
  · rintro ⟨-, -, -, h3, -⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 ((Nat.succ_pos 2).trans_eq h3.symm)
    obtain rfl := Nat.eq_sub_of_add_eq (Finset.mem_filter.1 hv).2.symm
    clear hv
    revert v
    decide
  · rintro rfl
    decide

/-- Non-example. The graph 2221 branches first at the quadruple point `2`, of which only one
neighbour is univalent. -/
theorem not_izumi2221 : ¬ HasUnivalentQuadruplePoint PointedGraph.izumi2221 2 := by
  rw [iff_card (l := ![0, 1, 2, 3, 4, 3, 4, 3]) ⟨rfl, by decide, by decide⟩]
  decide

/-- The Haagerup graph has no three vertices of equal depth. -/
theorem not_card_eq_three (n : ℕ) :
    (Finset.univ.filter fun v : Fin 10 => ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6] v = n + 1).card ≠ 3 := by
  intro h
  obtain ⟨v, hv⟩ := Finset.card_pos.1 ((Nat.succ_pos 2).trans_eq h.symm)
  obtain rfl := Nat.eq_sub_of_add_eq (Finset.mem_filter.1 hv).2.symm
  clear hv
  revert v
  decide

/-- Non-example. The first branch point of the Haagerup graph is a triple point. -/
theorem not_haagerup (n : ℕ) : ¬ HasUnivalentQuadruplePoint PointedGraph.haagerup n := by
  rw [iff_card (l := ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6]) ⟨rfl, by decide, by decide⟩]
  rintro ⟨-, -, -, h3, -⟩
  exact absurd h3 (not_card_eq_three n)

/-- Non-example. In the graph `0 = 1 - 2`, with three further vertices joined to `2`, a double edge
comes before the quadruple point. -/
theorem not_of_double_edge {G : PointedGraph (Fin 6)} (h0 : G.base = 0)
    (h : G.adj = ![![0, 2, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 1, 1],
      ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0]]) : ¬ HasUnivalentQuadruplePoint G 2 := by
  have hl : IsLevel G ![0, 1, 2, 3, 3, 3] :=
    ⟨by rw [h0]; rfl, by rw [h]; decide, by rw [h, h0]; decide⟩
  rw [iff_card hl, h]
  decide

/-- Property. The depth of the branch point is unique. -/
theorem eq_of_hasUnivalentQuadruplePoint {G : PointedGraph V} {m n : ℕ}
    (hm : HasUnivalentQuadruplePoint G m) (hn : HasUnivalentQuadruplePoint G n) : m = n := by
  have key {m n : ℕ} (hm : HasUnivalentQuadruplePoint G m) (hn : HasUnivalentQuadruplePoint G n) :
      n ≤ m := by
    by_contra! h
    obtain ⟨v, hv⟩ := hn.2.1 (m + 1) h
    have h3 := hm.2.2.2.1
    rw [show {v | depth G v = (m : ℕ∞) + 1} = {v} from Set.ext fun w =>
      ⟨hv.2 w, fun h => h ▸ hv.1⟩, Set.ncard_singleton] at h3
    omega
  exact (key hn hm).antisymm (key hm hn)

end Published2.PointedGraph.QuadruplePointSanity
