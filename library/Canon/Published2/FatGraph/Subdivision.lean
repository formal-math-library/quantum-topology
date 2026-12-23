import Canon.Lemmas.Links2.Graph.LastStrand

/-!
# Subdivision of a fat graph

If the edges of a fat graph are cut into pieces, at new vertices that meet two edges each, the
surface on which it lies and its faces stay the same.

## Main definitions

* `Published2.FatGraph.subdivision Γ f hf`: the fat graph `Γ` with its edges cut into the strands
  of a map `f` of its graph.
-/

namespace Published2.FatGraph

variable {V L W K : Type*}

/-- The subdivision of a fat graph `Γ` along a map `f` of its graph: every edge is cut, at the
points that `f` takes to vertices, into as many pieces as the edge path over which `f` runs along it
has edges. The oriented links are the strands of `f`. At a vertex of `Γ` the last strands of the
links that point to it have the cyclic order of these links, and at a cut the two strands that end
there follow each other. The faces stay the same, and those that were marked are marked.

See more: standard textbooks
Convention: no edge may be taken to a vertex, as it would have no strands. -/
def subdivision (Γ : FatGraph V L) {Δ : LinkGraph W K} (f : GraphMap Γ.toLinkGraph Δ)
    (hf : ∀ e, f.onEdge e ≠ []) : FatGraph f.SubdivisionVertex f.Strand where
  toLinkGraph := f.subdivision
  next :=
    { toFun := fun s => if h : s.index + 1 < (f.onEdge s.edge).length then f.otherStrand s h
        else f.lastStrand hf (Γ.next s.edge)
      invFun := fun s => if h : s.index + 1 < (f.onEdge s.edge).length then f.otherStrand s h
        else f.lastStrand hf (Γ.next.symm s.edge)
      left_inv := fun s => by
        by_cases h : s.index + 1 < (f.onEdge s.edge).length
        · simp only [dif_pos h, dif_pos (f.otherStrand_lt s h), f.otherStrand_otherStrand]
        · simp only [dif_neg h, dif_neg (f.not_lt_lastStrand hf _)]
          exact (congrArg _ (Γ.next.symm_apply_apply _)).trans (f.eq_lastStrand hf s h)
      right_inv := fun s => by
        by_cases h : s.index + 1 < (f.onEdge s.edge).length
        · simp only [dif_pos h, dif_pos (f.otherStrand_lt s h), f.otherStrand_otherStrand]
        · simp only [dif_neg h, dif_neg (f.not_lt_lastStrand hf _)]
          exact (congrArg _ (Γ.next.apply_symm_apply _)).trans (f.eq_lastStrand hf s h) }
  target_next s := by
    by_cases h : s.index + 1 < (f.onEdge s.edge).length
    · exact (congrArg _ (dif_pos h)).trans (f.target_otherStrand s h)
    · refine (congrArg _ (dif_neg h)).trans ?_
      rw [f.target_of_not_lt s h, f.target_of_not_lt _ (f.not_lt_lastStrand hf _)]
      exact congrArg _ (Γ.target_next _)
  sameCycle s t hst := by
    by_cases h : s.index + 1 < (f.onEdge s.edge).length
    · rcases f.eq_or_eq_otherStrand s t h hst with rfl | rfl
      · exact .rfl
      · exact ⟨1, dif_pos h⟩
    · by_cases h' : t.index + 1 < (f.onEdge t.edge).length
      · rw [f.target_of_not_lt s h, f.target_of_lt t h'] at hst
        cases hst
      · rw [f.target_of_not_lt s h, f.target_of_not_lt t h'] at hst
        have := Γ.finite_links
        rw [← f.eq_lastStrand hf s h, ← f.eq_lastStrand hf t h']
        exact GraphMap.sameCycle_of_semiconj
          (fun e => by symm; exact dif_neg (f.not_lt_lastStrand hf e))
          (Γ.sameCycle _ _ (Sum.inl_injective hst))
  finite_links := have := Γ.finite_links; f.finite_strand
  finite_vertices := by
    have := Γ.finite_links
    have := Γ.finite_vertices
    have := f.finite_strand
    infer_instance
  marked := {s | s.edge ∈ Γ.marked}
  marked_face s := by
    by_cases h : s.index + 1 < (f.onEdge s.edge).length
    · refine Eq.to_iff (congrArg (· ∈ Γ.marked) ?_)
      exact (congrArg (fun t => Γ.reverse (GraphMap.Strand.edge t)) (dif_pos h)).trans
        (Γ.reverse_reverse _)
    · refine (Eq.to_iff (congrArg (· ∈ Γ.marked) ?_)).trans (Γ.marked_face s.edge)
      exact congrArg (fun t => Γ.reverse (GraphMap.Strand.edge t)) (dif_neg h)
  markedVertices := Sum.inl '' Γ.markedVertices
  target_ne_markedVertices := by
    rintro s _ ⟨x, hx, rfl⟩ hs
    by_cases h : s.index + 1 < (f.onEdge s.edge).length
    · rw [f.target_of_lt s h] at hs
      cases hs
    · rw [f.target_of_not_lt s h] at hs
      exact Γ.target_ne_markedVertices _ x hx (Sum.inl_injective hs)

end Published2.FatGraph
