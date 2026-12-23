import Canon.Export.Knot.NormalPattern
import Canon.Lemmas.Links2.PureComplex
import Canon.Published2.Pseudomanifold.Basic.Sanity
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Published2.Pseudomanifold.WithBoundary

/-!
# Tests for pseudomanifolds with boundary

A simplex is a pseudomanifold with boundary; three triangles at one edge are none, nor is a triangle
with an edge attached to it. In dimension zero there may be two points. In positive dimension the
pseudomanifolds are those with empty boundary. In dimension three the pseudomanifolds of the
library's arc patterns are described.
-/

namespace Published2.Pseudomanifold.WithBoundarySanity

open PureComplex

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- Example. A simplex of dimension `n` is a pseudomanifold with boundary. -/
theorem isPseudomanifoldWithBoundary_top :
    IsPseudomanifoldWithBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) n := by
  refine ⟨fun s _ => ⟨Finset.univ, ⟨Finset.univ_nonempty, Finset.card_fin _⟩, s.subset_univ⟩,
    fun r _ => ?_⟩
  refine (Set.encard_le_encard (t := {Finset.univ}) fun s hs => ?_).trans (by simp)
  exact Finset.eq_univ_of_card s (by rw [hs.1.2, Fintype.card_fin])

/-- Non-example. Three triangles at one edge are no pseudomanifold with boundary. -/
theorem not_isPseudomanifoldWithBoundary_book {K : PreAbstractSimplicialComplex (Fin 5)}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}} : Finset (Finset (Fin 5))), s ⊆ t) :
    ¬ IsPseudomanifoldWithBoundary K 2 := by
  intro h
  have h1 := h.encard_facets_le {0, 1}
    ⟨⟨{0, 1, 2}, ⟨(hK _).2 (by decide), by decide⟩, by decide⟩, by decide⟩
  have h2 : (({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}} : Finset (Finset (Fin 5))) :
      Set (Finset (Fin 5))) ⊆ {s ∈ facets K 2 | {0, 1} ⊆ s} := fun s hs => by
    have hs' : s ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}} : Finset (Finset (Fin 5))) := hs
    refine ⟨⟨(hK s).2 ?_, ?_⟩, ?_⟩ <;> revert s <;> decide
  have h3 := (Set.encard_le_encard h2).trans h1
  rw [Set.encard_coe_eq_coe_finsetCard] at h3
  exact absurd h3 (by decide)

/-- Non-example. A triangle with an edge attached to it at a vertex is no pseudomanifold with
boundary: the edge lies in no triangle. -/
theorem not_isPseudomanifoldWithBoundary_kite {K : PreAbstractSimplicialComplex (Fin 4)}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧
      ∃ t ∈ ({{0, 1, 2}, {2, 3}} : Finset (Finset (Fin 4))), s ⊆ t) :
    ¬ IsPseudomanifoldWithBoundary K 2 := by
  intro h
  obtain ⟨t, ⟨ht, hcard⟩, h'⟩ := h.isPure {2, 3} ((hK _).2 (by decide))
  have h1 := ((hK t).1 ht).2
  clear ht
  revert t
  decide

/-- Property. In positive dimension a pseudomanifold is a pseudomanifold with boundary whose
boundary is empty. -/
theorem isPseudomanifold_iff (hn : 0 < n) :
    IsPseudomanifold K n ↔ IsPseudomanifoldWithBoundary K n ∧ boundary K n = ⊥ := by
  constructor
  · intro h
    refine ⟨⟨h.isPure, fun r hr => ?_⟩, BasicSanity.boundary_eq_bot h⟩
    have h1 := h.ncard_facets r hr
    rw [← (Set.finite_of_ncard_ne_zero (by rw [h1]; decide)).cast_ncard_eq, h1]
    rfl
  · rintro ⟨h, hb⟩
    refine ⟨h.isPure, fun r hr => ?_⟩
    have h1 := h.encard_facets_le r hr
    have hf := Set.finite_of_encard_le_coe (k := 2) h1
    rw [← hf.cast_ncard_eq] at h1
    have h2 : {s ∈ facets K n | r ⊆ s}.ncard ≤ 2 := by exact_mod_cast h1
    have h3 : {s ∈ facets K n | r ⊆ s}.ncard ≠ 0 := fun h0 => by
      obtain ⟨t, ht⟩ := hr.1
      exact absurd ((Set.ncard_eq_zero hf).1 h0 ▸ ht) (Set.notMem_empty t)
    have h4 : {s ∈ facets K n | r ⊆ s}.ncard ≠ 1 := fun h0 => by
      obtain ⟨u, hu⟩ := Set.ncard_eq_one.1 h0
      have hu' : u ∈ {s ∈ facets K n | r ⊆ s} := hu ▸ Set.mem_singleton u
      have hne : r.Nonempty := Finset.card_pos.1 (hr.2.symm ▸ hn)
      have h5 : r ∈ boundary K n := ⟨hne, r, (K.isRelLowerSet_faces hu'.1.1).2 hu'.2 hne,
        Finset.Subset.refl r, hr.2, u, ⟨hu'.1.1, hu'.2, hu'.1.2⟩, fun w hw =>
          hu.subset ⟨⟨hw.1, hw.2.2⟩, hw.2.1⟩⟩
      rw [hb] at h5
      exact h5
    omega

/-- Example and non-example. A complex of points is a pseudomanifold with boundary, of dimension
zero, exactly when there are at most two points. -/
theorem isPseudomanifoldWithBoundary_points_iff {m : ℕ} : IsPseudomanifoldWithBoundary
    (PreAbstractSimplicialComplex.skeleton (Fin (m + 1)) 0) 0 ↔ m + 1 ≤ 2 := by
  have hcount := BasicSanity.encard_facets_points (m := m + 1)
  refine ⟨fun h => ?_, fun h => ⟨fun s hs => ⟨s, ⟨hs, ?_⟩, subset_rfl⟩, fun r hr => ?_⟩⟩
  · have h1 := h.encard_facets_le ∅ ⟨⟨{0}, ⟨⟨Finset.singleton_nonempty 0, le_rfl⟩, rfl⟩,
      Finset.empty_subset _⟩, rfl⟩
    rw [hcount] at h1
    exact_mod_cast h1
  · exact le_antisymm hs.2 (Finset.card_pos.2 hs.1)
  · rw [Finset.card_eq_zero.1 hr.2, hcount]
    exact_mod_cast h

/-- A chain of tetrahedra at a set `e` of vertices is a path in the dual graph of a complex `L` whose
tetrahedra are those of `K` that contain `e`. -/
private theorem eqvGen_iff_reachable {L : PreAbstractSimplicialComplex V} {e : Finset V}
    (hL : ∀ s, s ∈ facets L 3 ↔ s ∈ facets K 3 ∧ e ⊆ s) (s t : facets L 3) :
    Relation.EqvGen (Export.IsAdjacentAt K e) s t ↔ (dualGraph L 3).Reachable s t := by
  classical
  constructor
  · have key {a b : Finset V} (h : Relation.EqvGen (Export.IsAdjacentAt K e) a b) :
        a = b ∨ ∃ ha hb, (dualGraph L 3).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      induction h with
      | rel a b h =>
        obtain ⟨ha, ha4, hb, hb4, F, hF, heF, hFa, hFb⟩ := h
        have ha' := (hL a).2 ⟨⟨ha, ha4⟩, heF.trans hFa⟩
        have hb' := (hL b).2 ⟨⟨hb, hb4⟩, heF.trans hFb⟩
        exact or_iff_not_imp_left.2 fun hab => ⟨ha', hb', SimpleGraph.Adj.reachable
          ⟨fun h => hab (congrArg Subtype.val h), F, ⟨⟨a, ha', hFa⟩, hF⟩, hFa, hFb⟩⟩
      | refl a => exact .inl rfl
      | symm a b _ ih => exact ih.imp Eq.symm fun ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩
      | trans a b c _ _ ih ih' =>
        rcases ih with rfl | ⟨ha, _, h⟩
        · exact ih'
        · rcases ih' with rfl | ⟨_, hc, h'⟩
          · exact .inr ⟨ha, _, h⟩
          · exact .inr ⟨ha, hc, h.trans h'⟩
    intro h
    rcases key h with h | ⟨_, _, h⟩
    · exact Subtype.ext h ▸ .refl s
    · exact h
  · rintro ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons u v _ huv _ ih =>
      obtain ⟨hu, heu⟩ := (hL u).1 u.2
      obtain ⟨hv, hev⟩ := (hL v).1 v.2
      exact .trans _ _ _ (.rel _ _ ⟨hu.1, hu.2, hv.1, hv.2, u.1 ∩ v.1, (dualGraph_adj_iff u v).1 huv,
        Finset.subset_inter heu hev, Finset.inter_subset_left, Finset.inter_subset_right⟩) ih

/-- Link. The pseudomanifolds of dimension three of the library's arc patterns are the finite
pseudomanifolds with boundary that are strongly connected and in which the stars of the edges are
so, too. -/
theorem isPseudomanifold_export_iff : Export.IsPseudomanifold K ↔
    K.faces.Finite ∧ IsPseudomanifoldWithBoundary K 3 ∧ IsStronglyConnected K 3 ∧
      ∀ e : K.faces, e.1.card = 2 → IsStronglyConnected (K.simplexStar e) 3 := by
  have hK (s) : s ∈ facets K 3 ↔ s ∈ facets K 3 ∧ ∅ ⊆ s := (and_iff_left s.empty_subset).symm
  have h2 (r : Finset V) : {s ∈ facets K 3 | r ⊆ s} = {t | t ∈ K.faces ∧ t.card = 4 ∧ r ⊆ t} :=
    Set.ext fun s => and_assoc
  constructor
  · intro h
    have hpure : IsPure K 3 := fun s hs =>
      (h.exists_tetrahedron s hs).imp fun t ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
    refine ⟨h.finite_faces, ⟨hpure, fun r hr => ?_⟩, ?_, fun e he => ?_⟩
    · rw [h2, ← (h.finite_faces.subset fun s hs => hs.1).cast_ncard_eq]
      exact_mod_cast h.ncard_tetrahedra_le r (mem_faces_of_mem_ridges three_pos hr) hr.2
    · obtain ⟨s, hs⟩ := h.nonempty
      obtain ⟨t, ht, -⟩ := hpure s hs
      exact { preconnected := fun s t => (eqvGen_iff_reachable hK s t).1
                (h.strongly_connected s s.2.1 s.2.2 t t.2.1 t.2.2)
              nonempty := ⟨t, ht⟩ }
    · have hL (s) := hpure.mem_facets_simplexStar e (a := s)
      obtain ⟨t, ht, het⟩ := hpure e e.2
      refine { preconnected := fun s t => (eqvGen_iff_reachable hL s t).1 ?_
               nonempty := ⟨t, (hL t).2 ⟨ht, het⟩⟩ }
      obtain ⟨hs, hes⟩ := (hL s).1 s.2
      obtain ⟨ht, het⟩ := (hL t).1 t.2
      exact h.connected_at_edge e e.2 he s hs.1 hs.2 hes t ht.1 ht.2 het
  · rintro ⟨hf, h, hc, he⟩
    obtain ⟨t⟩ := hc.nonempty
    refine ⟨hf, ⟨t, t.2.1⟩, fun s hs => ?_, fun r hr hr3 => ?_, fun s hs hs4 t ht ht4 => ?_,
      fun e heK he2 s hs hs4 hes t ht ht4 het => ?_⟩
    · exact (h.isPure s hs).imp fun t ht => ⟨ht.1.1, ht.1.2, ht.2⟩
    · have h1 := h.encard_facets_le r (h.isPure.mem_ridges hr hr3)
      rw [h2, ← (hf.subset fun s hs => hs.1).cast_ncard_eq] at h1
      exact_mod_cast h1
    · exact (eqvGen_iff_reachable hK ⟨s, hs, hs4⟩ ⟨t, ht, ht4⟩).2 (hc.preconnected _ _)
    · have hL (s) := h.isPure.mem_facets_simplexStar ⟨e, heK⟩ (a := s)
      exact (eqvGen_iff_reachable hL ⟨s, (hL s).2 ⟨⟨hs, hs4⟩, hes⟩⟩
        ⟨t, (hL t).2 ⟨⟨ht, ht4⟩, het⟩⟩).2 ((he ⟨e, heK⟩ he2).preconnected _ _)

end Published2.Pseudomanifold.WithBoundarySanity
