/-
Tests of the subdivision of an edge.
-/
import Mathlib.Tactic
import Canon.Lemmas.Links3.Graph.TriangleExample
import Canon.Published3.Graph.SubdivideEdge

/-!
# Subdividing an edge, tested

The new vertex has two edges, the rest of the graph and the connected components stay as they are.
A side and the loop of a triangle with a loop are subdivided.
-/

namespace Published3.SubdivideEdgeSanity

open Graph

variable {α β : Type*} {G : Graph α β} {e f : β} {x y a b : α}

/-- Property. The new vertex lies on two edges: the subdivided edge and the added one. -/
theorem inc_none (h : G.IsLink e x y) {g : Option β} :
    (subdivideEdge h).Inc g none ↔ g = some e ∨ g = none := by
  rcases g with _ | g
  · exact iff_of_true ⟨some y, Sym2.eq_swap⟩ (.inr rfl)
  · constructor
    · rintro ⟨w, ⟨hg, -⟩ | ⟨-, a, b, -, ha, -⟩⟩
      · exact .inl (congrArg some hg)
      · cases ha
    · rintro (h | h)
      · exact ⟨some x, .inl ⟨Option.some_injective _ h, Sym2.eq_swap⟩⟩
      · cases h

/-- Property. The edge and the added edge form a path from `x` over the new vertex to `y`. -/
theorem isLink_path (h : G.IsLink e x y) :
    (subdivideEdge h).IsLink (some e) (some x) none ∧ (subdivideEdge h).IsLink none none (some y) :=
  ⟨.inl ⟨rfl, rfl⟩, Sym2.eq_swap⟩

/-- Property. The links between old vertices are those of the other edges of the graph. -/
theorem isLink_some (h : G.IsLink e x y) {g : Option β} :
    (subdivideEdge h).IsLink g (some a) (some b) ↔ ∃ f, g = some f ∧ f ≠ e ∧ G.IsLink f a b := by
  rcases g with _ | g
  · refine iff_of_false (fun h => ?_) (fun ⟨f, hf, _⟩ => nomatch hf)
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
  · constructor
    · rintro (⟨-, h⟩ | ⟨hg, a', b', hl, ha, hb⟩)
      · rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
      · cases ha; cases hb; exact ⟨g, rfl, hg, hl⟩
    · rintro ⟨f, hf, hfe, hl⟩
      cases hf
      exact .inr ⟨hfe, a, b, hl, rfl, rfl⟩

/-- Property. Two vertices of the graph are connected after the subdivision exactly when they are
connected before. -/
theorem reachable_some_iff (h : G.IsLink e x y) :
    (subdivideEdge h).Reachable (some a) (some b) ↔ G.Reachable a b := by
  constructor
  · rintro ⟨ha, hw⟩
    have key : ∀ v : Option α, Relation.ReflTransGen (subdivideEdge h).Adj (some a) v →
        Relation.ReflTransGen G.Adj a (v.getD x) := by
      intro v hv
      induction hv with
      | refl => exact .refl
      | @tail v w _ hvw ih =>
        obtain ⟨g, hg⟩ := hvw
        refine ih.trans ?_
        rcases g with _ | g
        · rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [.single h.symm.adj, .single h.adj]
        · rcases hg with ⟨-, hg⟩ | ⟨-, a', b', hl, rfl, rfl⟩
          · rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .refl
          · exact .single hl.adj
    refine ⟨?_, key _ hw⟩
    simpa [subdivideEdge] using ha
  · rintro ⟨ha, hw⟩
    refine ⟨.inr ⟨a, ha, rfl⟩, ?_⟩
    clear ha
    induction hw with
    | refl => exact .refl
    | tail _ hvw ih =>
      obtain ⟨g, hg⟩ := hvw
      by_cases hge : g = e
      · subst hge
        have h1 := isLink_path h
        rcases hg.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (ih.tail h1.1.adj).tail h1.2.adj
        · exact (ih.tail h1.2.symm.adj).tail h1.1.symm.adj
      · exact ih.tail ((isLink_some h).2 ⟨g, rfl, hge, hg⟩).adj

/-- Property. The choice of the end that the edge keeps does not matter: the graphs for the two
choices differ by the names of the edge and the added edge. -/
theorem isLink_symm_iff [DecidableEq β] (h : G.IsLink e x y) {g : Option β} {v w : Option α} :
    (subdivideEdge h.symm).IsLink (Equiv.swap none (some e) g) v w ↔
      (subdivideEdge h).IsLink g v w := by
  rcases g with _ | g
  · rw [Equiv.swap_apply_left]
    exact ⟨fun h => h.elim (·.2) fun h => (h.1 rfl).elim, fun h => .inl ⟨rfl, h⟩⟩
  · by_cases hg : g = e
    · subst hg
      rw [Equiv.swap_apply_right]
      exact ⟨fun h => .inl ⟨rfl, h⟩, fun h => h.elim (·.2) fun h => (h.1 rfl).elim⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hg)]
      exact or_congr (by simp [hg]) .rfl

open Triangle

/-- Value. The subdivided side of the triangle leads from the corner `0` over the new vertex to the
corner `2`. -/
theorem isLink_subdivideEdge_side :
    (subdivideEdge isLink_side).IsLink (some 2) (some 0) none ∧
      (subdivideEdge isLink_side).IsLink none none (some 2) :=
  isLink_path isLink_side

/-- Value. The corners `0` and `2` of the triangle are no longer neighbours when the side between
them is subdivided. -/
theorem not_adj_subdivideEdge_side : ¬ (subdivideEdge isLink_side).Adj (some 0) (some 2) := by
  rintro ⟨g, hg⟩
  obtain ⟨f, -, hf, hl⟩ := (isLink_some isLink_side).1 hg
  change ends f = s(0, 2) at hl
  revert f
  decide

/-- Value. The subdivided loop consists of two parallel edges. -/
theorem isLink_subdivideEdge_loop (g : Option (Fin 5)) :
    (subdivideEdge isLink_loop).IsLink g (some 2) none ↔ g = some 4 ∨ g = none := by
  rw [← inc_none isLink_loop]
  constructor
  · exact fun h => h.inc_right
  · intro h
    rcases (inc_none isLink_loop).1 h with rfl | rfl
    exacts [(isLink_path isLink_loop).1, (isLink_path isLink_loop).2.symm]

end Published3.SubdivideEdgeSanity
