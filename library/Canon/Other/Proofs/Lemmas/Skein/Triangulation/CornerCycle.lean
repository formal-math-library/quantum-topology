import Canon.Other.Proofs.Lemmas.Skein.SeedCompatibility

/-!
# Cycles of corners

When turning about a vertex comes back to a corner, the corners met form one class, and all their
sides lie on interior edges: a vertex round which corners close up has no end of a boundary edge.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F) [Finite F] {c : F × Fin 3}

/-- A corner reached from a corner that comes back to itself comes back to it. -/
theorem reflTransGen_of_reflTransGen_cycle (hc : Relation.TransGen G.NextCorner c c)
    {x : F × Fin 3} (hx : Relation.ReflTransGen G.NextCorner c x) :
    Relation.ReflTransGen G.NextCorner x c := by
  induction hx with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    rcases ih.cases_head with rfl | ⟨z, hz, hzc⟩
    · obtain ⟨z, hz, hzc⟩ := Relation.TransGen.head'_iff.1 hc
      exact G.nextCorner_rightUnique hz hxy ▸ hzc
    · exact G.nextCorner_rightUnique hz hxy ▸ hzc

/-- The corners of a cycle form a class under turning about the vertex. -/
theorem reflTransGen_iff_of_nextCorner (hc : Relation.TransGen G.NextCorner c c)
    {x y : F × Fin 3} (h : G.NextCorner x y) :
    Relation.ReflTransGen G.NextCorner c x ↔ Relation.ReflTransGen G.NextCorner c y := by
  refine ⟨fun hx => hx.tail h, fun hy => ?_⟩
  rcases hy.cases_tail with rfl | ⟨z, hcz, hzy⟩
  · obtain ⟨z, hcz, hzy⟩ := Relation.TransGen.tail'_iff.1 hc
    exact G.nextCorner_leftUnique hzy h ▸ hcz
  · exact G.nextCorner_leftUnique hzy h ▸ hcz

/-- Both sides at a corner of a cycle lie on interior edges. -/
theorem isInteriorEdge_of_cycle (hc : Relation.TransGen G.NextCorner c c) {x : F × Fin 3}
    (hx : Relation.ReflTransGen G.NextCorner c x) :
    G.IsInteriorEdge (G.side x.1 x.2) ∧ G.IsInteriorEdge (G.side x.1 (x.2 + 1)) := by
  have two : ∀ p q : F × Fin 3, G.side p.1 p.2 = G.side q.1 q.2 → p ≠ q →
      G.IsInteriorEdge (G.side q.1 q.2) := fun p q h hne => by
    refine (G.ncard_incidences _).resolve_left fun h1 => ?_
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h1
    exact hne ((ha.subset (show p ∈ {r : F × Fin 3 | G.side r.1 r.2 = G.side q.1 q.2} from h)).trans
      (ha.subset (show q ∈ {r : F × Fin 3 | G.side r.1 r.2 = G.side q.1 q.2} from rfl)).symm)
  have hxx : Relation.TransGen G.NextCorner x x := by
    rcases hx.cases_tail with rfl | ⟨z, hcz, hzx⟩
    · exact hc
    · exact Relation.TransGen.tail' ((G.reflTransGen_of_reflTransGen_cycle hc hx).trans hcz) hzx
  obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.1 hxx
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.1 hxx
  exact ⟨two (y.1, y.2 + 1) x hy.1 hy.2, two z (x.1, x.2 + 1) hz.1.symm hz.2.symm⟩

end Canon.TriangleGluing
