import Canon.Lemmas.Links2.Graph.Examples
import Canon.Published2.Graph.AtLeastTrivalent

/-!
# Tests for graphs that are at least trivalent

The rose with two petals is at least trivalent, also without marked vertices. The circle is it only
if its vertex is marked, and a segment only if both ends are. An at least trivalent graph with `n`
vertices, none of them marked, has at least `3 n / 2` edges.
-/

namespace Published2.Graph.AtLeastTrivalentSanity

/-- The rose with two petals is at least trivalent: its vertex has the valence four. -/
theorem isAtLeastTrivalent_rose_two : IsAtLeastTrivalent (rose (Fin 2)) ∅ := fun x _ => by
  have h : {e | (rose (Fin 2)).source e = x} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  rw [h, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  decide

/-- The circle, a rose with one petal, is at least trivalent exactly if its vertex is marked. -/
theorem isAtLeastTrivalent_rose_one_iff (P : Set Unit) : IsAtLeastTrivalent (rose (Fin 1)) P ↔ () ∈ P := by
  refine ⟨fun h => by_contra fun hP => ?_, fun h x hx => absurd h hx⟩
  have h1 : {e | (rose (Fin 1)).source e = ()} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  have h2 := h () hP
  rw [h1, Set.encard_univ, ENat.card_eq_coe_fintype_card] at h2
  exact absurd h2 (by decide)

/-- A segment is at least trivalent exactly if both ends are marked. -/
theorem isAtLeastTrivalent_segment_iff (P : Set Bool) : IsAtLeastTrivalent segment P ↔ P = Set.univ := by
  refine ⟨fun h => Set.eq_univ_of_forall fun x => by_contra fun hx => ?_, fun h x hx =>
    absurd (h ▸ Set.mem_univ x) hx⟩
  have h1 : {e | segment.source e = x} = {!x} := by
    ext e
    revert e x
    simp [segment, LinkGraph.source]
  have h2 := h x hx
  rw [h1, Set.encard_singleton] at h2
  exact absurd h2 (by decide)

/-- A finite graph that is at least trivalent without marked vertices has at least `3 / 2` times as
many edges as vertices, and each edge is counted twice here, once for each orientation. -/
theorem three_mul_card_le {V L : Type*} [Fintype V] [Fintype L] {Γ : LinkGraph V L}
    (h : IsAtLeastTrivalent Γ ∅) : 3 * Fintype.card V ≤ Fintype.card L := by
  classical
  have h1 (x : V) : 3 ≤ (Finset.univ.filter fun e => Γ.source e = x).card := by
    have := h x (Set.notMem_empty x)
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_ofPred] at this
    exact_mod_cast this
  calc 3 * Fintype.card V = ∑ _x : V, 3 := by simp [mul_comm]
    _ ≤ ∑ x : V, (Finset.univ.filter fun e => Γ.source e = x).card :=
      Finset.sum_le_sum fun x _ => h1 x
    _ = Fintype.card L := (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

end Published2.Graph.AtLeastTrivalentSanity
