import Canon.Lemmas.Links2.SimpleLink.Generated
import Canon.Published2.Pseudomanifold.Basic
import Canon.Published2.TripleLine

/-!
# Tests for triple lines

In a simple polyhedron the true vertices are the vertices at which four triple edges end, and a
triple line is determined by its first edge.

In the triangles of a four-simplex, which form a simple polyhedron, the triple lines are the edges.
In the suspension of the edges of a tetrahedron two true vertices are joined by triple lines with
two edges.
-/

namespace Published2.TripleLineTests

open SimpleLink TripleLine

section General

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- A closed surface has no triple edge. -/
theorem singularGraph_eq_bot (h : Pseudomanifold.IsPseudomanifold K 2) : singularGraph K = ⊥ := by
  ext v w
  refine iff_of_false (fun hvw => ?_) id
  have := hvw.2.symm.trans (h.ncard_facets _ hvw.1)
  omega

/-- The triple edges at a vertex lead to the vertices of its link that lie on three edges. -/
theorem adj_iff_ncard_link (v w : V) : (singularGraph K).Adj v w ↔
    {e | (e ∈ (K.link {v}).faces ∧ e.card = 2) ∧ w ∈ e}.ncard = 3 :=
  Links.SimpleLink.isTripleEdge_iff_ncard w

/-- Four triple edges end at a true vertex. -/
theorem ncard_neighborSet (hK : PureComplex.IsPure K 2) {v : V} (hv : (K.link {v}).faces.Finite)
    (h : IsTrueVertex K v) : ((singularGraph K).neighborSet v).ncard = 4 :=
  Links.SimpleLink.ncard_isTripleEdge_of_tetrahedralGraph hK hv h

/-- In a simple polyhedron this property characterises the true vertices. -/
theorem isTrueVertex_iff_ncard (hK : PureComplex.IsPure K 2) {v : V}
    (hv : (K.link {v}).faces.Finite) (h : IsSimpleLink (SimplicialRealization (K.link {v}))) :
    IsTrueVertex K v ↔ ((singularGraph K).neighborSet v).ncard = 4 := by
  refine ⟨ncard_neighborSet hK hv, fun h4 => ?_⟩
  rcases h with h | h | h
  · exact absurd (h4.symm.trans (Links.SimpleLink.ncard_isTripleEdge_of_circle hK hv h))
      (by decide)
  · exact absurd (h4.symm.trans (Links.SimpleLink.ncard_isTripleEdge_of_circleWithDiameter hK hv h))
      (by decide)
  · exact h

/-- The way back along a triple line is a triple line. -/
theorem isTripleLine_reverse {v w : V} {p : (singularGraph K).Walk v w} (hp : IsTripleLine p) :
    IsTripleLine p.reverse := by
  refine ⟨p.length_reverse.symm ▸ hp.length_pos, hp.isTrail.reverse, fun i hi => ?_⟩
  rw [SimpleGraph.Walk.length_reverse] at hi ⊢
  rw [SimpleGraph.Walk.getVert_reverse, hp.isTrueVertex_iff _ (Nat.sub_le _ _)]
  omega

omit [DecidableEq V] in
/-- A trail does not turn round. -/
theorem getVert_ne {G : SimpleGraph V} {v w : V} {p : G.Walk v w} (hp : p.IsTrail) {i : ℕ}
    (hi : i + 2 ≤ p.length) : p.getVert (i + 2) ≠ p.getVert i := fun h => by
  have h0 : i < p.edges.length := by rw [p.length_edges]; omega
  have h1 : i + 1 < p.edges.length := by rw [p.length_edges]; omega
  have := (hp.edges_nodup.getElem_inj_iff (hi := h0) (hj := h1)).1 (by
    rw [SimpleGraph.Walk.getElem_edges, SimpleGraph.Walk.getElem_edges, h, Sym2.eq_swap])
  omega

/-- Two triple lines with the same first edge agree, if the triple lines are one-dimensional
manifolds away from the true vertices. -/
theorem eq_copy_of_getVert_eq
    (hK : ∀ v, ¬ IsTrueVertex K v → ((singularGraph K).neighborSet v).encard ≤ 2) {v w w' : V}
    {p : (singularGraph K).Walk v w} {q : (singularGraph K).Walk v w'} (hp : IsTripleLine p)
    (hq : IsTripleLine q) (h : p.getVert 1 = q.getVert 1) : ∃ h : w = w', p.copy rfl h = q := by
  have key (i : ℕ) (hip : i + 1 ≤ p.length) (hiq : i + 1 ≤ q.length) :
      p.getVert i = q.getVert i ∧ p.getVert (i + 1) = q.getVert (i + 1) := by
    induction i with
    | zero => exact ⟨p.getVert_zero.trans q.getVert_zero.symm, h⟩
    | succ i ih =>
      obtain ⟨h0, h1⟩ := ih (by omega) (by omega)
      refine ⟨h1, by_contra fun h2 => ?_⟩
      have ht : ¬ IsTrueVertex K (p.getVert (i + 1)) := fun ht => by
        have := (hp.isTrueVertex_iff _ (by omega)).1 ht
        omega
      have h3 : ({p.getVert i, p.getVert (i + 2), q.getVert (i + 2)} : Set V).encard = 3 :=
        Set.encard_eq_three.2 ⟨_, _, _, (getVert_ne hp.isTrail hip).symm,
          h0 ▸ (getVert_ne hq.isTrail hiq).symm, h2, rfl⟩
      have h4 : ({p.getVert i, p.getVert (i + 2), q.getVert (i + 2)} : Set V) ⊆
          (singularGraph K).neighborSet (p.getVert (i + 1)) := by
        rintro _ (rfl | rfl | rfl)
        · exact (p.adj_getVert_succ (by omega)).symm
        · exact p.adj_getVert_succ hip
        · exact h1 ▸ q.adj_getVert_succ hiq
      exact absurd (h3.symm.le.trans ((Set.encard_le_encard h4).trans (hK _ ht))) (by norm_num)
  have hle {w w' : V} {p : (singularGraph K).Walk v w} {q : (singularGraph K).Walk v w'}
      (hp : IsTripleLine p) (hq : IsTripleLine q) (key : ∀ i, i + 1 ≤ p.length → i + 1 ≤ q.length →
        p.getVert i = q.getVert i ∧ p.getVert (i + 1) = q.getVert (i + 1)) :
      q.length ≤ p.length := by
    by_contra! hlt
    have hpos := hp.length_pos
    have h1 := (key (p.length - 1) (by omega) (by omega)).2
    rw [Nat.sub_add_cancel hpos] at h1
    have := (hq.isTrueVertex_iff _ hlt.le).1 (h1 ▸ (hp.isTrueVertex_iff _ le_rfl).2 (.inr rfl))
    omega
  have hl : p.length = q.length := (hle hq hp fun i hq hp => (key i hp hq).imp .symm .symm).antisymm
    (hle hp hq key)
  have hv (i : ℕ) (hi : i ≤ p.length) : p.getVert i = q.getVert i := by
    cases i with
    | zero => exact p.getVert_zero.trans q.getVert_zero.symm
    | succ i => exact (key i hi (hl ▸ hi)).2
  obtain rfl : w = w' := by
    rw [← p.getVert_length, hv _ le_rfl, hl, q.getVert_length]
  exact ⟨rfl, SimpleGraph.Walk.ext_getVert_le_length hl hv⟩

end General

/-- The triangles of a four-simplex form a simple polyhedron with five true vertices. -/
theorem isTrueVertex_simplexTriangles (v : Fin 5) :
    IsTrueVertex (SimplicialComplex.generatedBy (simplexTriangles : Set (Finset (Fin 5)))) v :=
  nonempty_homeomorph_link_simplexTriangles v

/-- **Example.**  The triple lines of this polyhedron are the edges of the simplex. -/
theorem isTripleLine_simplexTriangles_iff {v w : Fin 5}
    (p : (singularGraph (SimplicialComplex.generatedBy
      (simplexTriangles : Set (Finset (Fin 5))))).Walk v w) : IsTripleLine p ↔ p.length = 1 := by
  refine ⟨fun hp => ?_, fun hp => ⟨by omega, ?_, fun i hi => ?_⟩⟩
  · have := (hp.isTrueVertex_iff 1 hp.length_pos).1 (isTrueVertex_simplexTriangles _)
    omega
  · obtain - | ⟨h, - | ⟨h', q⟩⟩ := p
    · exact absurd hp zero_ne_one
    · simp
    · exact absurd hp (by simp)
  · exact iff_of_true (isTrueVertex_simplexTriangles _) (by omega)

/-- **Example.**  In the suspension of the edges of a tetrahedron the triple edges lead from a
vertex of the tetrahedron to the vertices of the suspension. -/
theorem adj_suspensionTriangles_iff (v : Fin 6) :
    (singularGraph (SimplicialComplex.generatedBy
      (suspensionTriangles : Set (Finset (Fin 6))))).Adj 5 v ↔ v = 0 ∨ v = 1 :=
  (isTripleEdge_generatedBy (by decide)).trans (by decide +revert)

/-- The true vertices are the vertices of the suspension. -/
theorem isTrueVertex_suspensionTriangles_iff (v : Fin 6) : IsTrueVertex
    (SimplicialComplex.generatedBy (suspensionTriangles : Set (Finset (Fin 6)))) v ↔
      v = 0 ∨ v = 1 := by
  refine ⟨fun h => ?_, nonempty_homeomorph_link_suspensionTriangles⟩
  have h3 : ∀ t ∈ suspensionTriangles, t.card = 3 := by decide
  have := (ncard_isTripleEdge_generatedBy h3 v).symm.trans
    (ncard_neighborSet (PureComplex.isPure_generatedBy h3) (Set.toFinite _) h)
  clear h
  decide +revert

/-- **Example.**  They are joined by a triple line through each vertex of the tetrahedron. -/
theorem exists_isTripleLine_suspensionTriangles :
    ∃ p : (singularGraph (SimplicialComplex.generatedBy
      (suspensionTriangles : Set (Finset (Fin 6))))).Walk 0 1,
      IsTripleLine p ∧ p.support = [0, 5, 1] := by
  set G := singularGraph (SimplicialComplex.generatedBy
    (suspensionTriangles : Set (Finset (Fin 6))))
  have h3 : ∀ t ∈ suspensionTriangles, t.card = 3 := by decide
  have h05 : G.Adj 0 5 := (isTripleEdge_generatedBy h3).2 (by decide)
  have h51 : G.Adj 5 1 := (isTripleEdge_generatedBy h3).2 (by decide)
  refine ⟨.cons h05 (.cons h51 .nil), ⟨Nat.two_pos, by simp, fun i hi => ?_⟩, rfl⟩
  rw [isTrueVertex_suspensionTriangles_iff]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
    change i ≤ 2 at hi
    omega
  · exact iff_of_true (.inl rfl) (.inl rfl)
  · exact iff_of_false (by change ¬ ((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1); decide) (by simp)
  · exact iff_of_true (.inr rfl) (.inr rfl)

end Published2.TripleLineTests
