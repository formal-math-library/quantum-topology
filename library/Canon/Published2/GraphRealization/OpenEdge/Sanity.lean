import Canon.Lemmas.Links2.Graph.Examples
import Canon.Lemmas.Links2.Graph.Realization
import Canon.Published2.GraphRealization.OpenEdge

/-!
# Tests for the open edges of a graph

The open edges are open intervals, disjoint for different edges, and what they leave of the graph
are its vertices.  The graph with one loop is a circle, and its open edge is the circle without a
point.
-/

namespace Published2.Graph.OpenEdgeTests

open Set unitInterval Realization

variable {V L : Type*} {Γ : LinkGraph V L}

/-- The reverse edge has the same open edge. -/
theorem openEdge_reverse (e : L) : openEdge Γ (Γ.reverse e) = openEdge Γ e := by
  have key (e : L) : openEdge Γ e ⊆ openEdge Γ (Γ.reverse e) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨σ t, ⟨symm_one ▸ symm_lt_symm.2 ht.2, symm_zero ▸ symm_lt_symm.2 ht.1⟩,
      edgePoint_reverse e t⟩
  refine (key e).antisymm' ?_
  have h := key (Γ.reverse e)
  rwa [Γ.reverse_reverse] at h

/-- The open edges of two different edges have no common point. -/
theorem disjoint_openEdge {e e' : L} (h : e' ≠ e) (h' : e' ≠ Γ.reverse e) :
    Disjoint (openEdge Γ e) (openEdge Γ e') := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', -, ht'⟩
  rcases (edgePoint_eq_edgePoint_iff ht.1.ne' ht.2.ne).1 ht'.symm with h1 | h1
  exacts [h h1.1, h' h1.1]

/-- The points on no open edge are the vertices. -/
theorem compl_iUnion_openEdge : (⋃ e, openEdge Γ e)ᶜ = range (vertex Γ) := by
  ext x
  rw [mem_compl_iff, mem_iUnion]
  constructor
  · intro h
    rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact ⟨v, rfl⟩
    · rcases eq_or_ne t 0 with rfl | h0
      · exact ⟨_, (edgePoint_zero e).symm⟩
      · rcases eq_or_ne t 1 with rfl | h1
        · exact ⟨_, (edgePoint_one e).symm⟩
        · exact absurd ⟨e, t, ⟨unitInterval.pos_iff_ne_zero.2 h0,
            unitInterval.lt_one_iff_ne_one.2 h1⟩, rfl⟩ h
  · rintro ⟨v, rfl⟩ ⟨e, t, ht, h⟩
    exact edgePoint_ne_vertex ht.1.ne' ht.2.ne v h

/-- **An open edge is an open interval**: the edge runs through it homeomorphically, and it is an
open subset of the graph. -/
theorem isOpenEmbedding_edgePoint (e : L) :
    Topology.IsOpenEmbedding (fun t : Ioo (0 : I) 1 => edgePoint Γ e t) ∧
      range (fun t : Ioo (0 : I) 1 => edgePoint Γ e t) = openEdge Γ e := by
  refine ⟨.of_continuous_injective_isOpenMap ((continuous_edgePoint e).comp continuous_subtype_val)
    ?_ fun U hU => ?_, ?_⟩
  · intro t t' h
    rcases (edgePoint_eq_edgePoint_iff t.2.1.ne' t.2.2.ne).1 h with h1 | h1
    exacts [Subtype.ext h1.2.symm, absurd h1.1.symm (Γ.reverse_ne e)]
  · have hU' : IsOpen (Subtype.val '' U) := isOpen_Ioo.isOpenMap_subtype_val U hU
    have key (e' : L) : edgePoint Γ e' ⁻¹' ((fun t : Ioo (0 : I) 1 => edgePoint Γ e t) '' U) =
        {t | e' = e ∧ t ∈ Subtype.val '' U} ∪ {t | e' = Γ.reverse e ∧ σ t ∈ Subtype.val '' U} := by
      ext s
      constructor
      · rintro ⟨t, ht, h⟩
        rcases (edgePoint_eq_edgePoint_iff t.2.1.ne' t.2.2.ne).1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        exacts [Or.inl ⟨h1, t, ht, rfl⟩, Or.inr ⟨h1, t, ht, (symm_symm _).symm⟩]
      · rintro (⟨rfl, t, ht, rfl⟩ | ⟨rfl, t, ht, h⟩)
        · exact ⟨t, ht, rfl⟩
        · refine ⟨t, ht, ?_⟩
          change edgePoint Γ e t = _
          rw [h, ← edgePoint_reverse e (σ s), symm_symm]
    refine isOpen_iff.2 fun e' => ?_
    rw [key]
    exact (isOpen_const.and hU').union (isOpen_const.and (hU'.preimage continuous_symm))
  · rw [openEdge, image_eq_range]

/-- The graph with one loop is a circle, and its open edge is the circle without a point. -/
theorem openEdge_loop : openEdge (rose Unit) ((), true) = {vertex (rose Unit) ()}ᶜ := by
  have h (e : Unit × Bool) : openEdge (rose Unit) e = openEdge (rose Unit) ((), true) := by
    obtain ⟨⟨⟩, _ | _⟩ := e
    exacts [openEdge_reverse (Γ := rose Unit) ((), true), rfl]
  rw [← range_unique (f := vertex (rose Unit)), ← compl_iUnion_openEdge, compl_compl,
    iUnion_congr h, iUnion_const]

end Published2.Graph.OpenEdgeTests
