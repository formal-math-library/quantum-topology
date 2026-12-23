import Canon.Lemmas.Links3.SimplicialComplex.OneSkeleton
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Published2.SimplicialPath
import Canon.Published3.SimplicialComplex.OneSkeleton
import Canon.Triangulation.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Tests for the one-skeleton of a simplicial complex

A graph is the one-skeleton of the complex that it defines. The graph of a finite complex is
connected exactly when the realisation of the complex is.
-/

namespace Published3.SimplicialComplex

namespace OneSkeletonSanity

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- Two vertices are adjacent when they are the vertices of a one-dimensional simplex. -/
theorem adj_iff_pair_mem [DecidableEq V] (v w : K.vertices) :
    (oneSkeleton K).Adj v w ↔ v ≠ w ∧ {v.1, w.1} ∈ K.faces :=
  oneSkeleton_adj_iff v w

/-- The edges are those of the two-skeleton. -/
theorem adj_iff_twoSkeleton (K : AbstractSimplicialComplex V) (v w : K.vertices) :
    (oneSkeleton K.toPreAbstractSimplicialComplex).Adj v w ↔
      (Published2.twoSkeleton K).Adj v.1 w.1 :=
  and_congr_left fun _ => not_congr Subtype.ext_iff

/-- The one-skeleton of the complex of the vertices and edges of a graph is this graph. -/
theorem nonempty_iso_ofSimpleGraph [DecidableEq V] (G : SimpleGraph V) :
    Nonempty (oneSkeleton
      (Geometry.AbstractSimplicialComplex.ofSimpleGraph G).toPreAbstractSimplicialComplex ≃g
        G) := by
  refine ⟨⟨⟨Subtype.val, fun v => ⟨v, Or.inl ⟨v, rfl⟩⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
  intro v w
  rw [adj_iff_pair_mem]
  change G.Adj v.1 w.1 ↔ v ≠ w ∧ _
  constructor
  · intro h
    refine ⟨fun e => h.ne (congrArg Subtype.val e), Or.inr ⟨s(v.1, w.1), h, ?_⟩⟩
    ext x
    simp
  · rintro ⟨hvw, ⟨x, hx⟩ | ⟨e, he, h⟩⟩
    · refine absurd (Subtype.ext ?_) hvw
      have hv : v.1 ∈ ({x} : Finset V) := hx ▸ Finset.mem_insert_self _ _
      have hw : w.1 ∈ ({x} : Finset V) :=
        hx ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hw]
    · have hv : v.1 ∈ e := by
        rw [← Sym2.mem_toFinset, h]
        simp
      have hw : w.1 ∈ e := by
        rw [← Sym2.mem_toFinset, h]
        simp
      rw [← SimpleGraph.mem_edgeSet,
        ← (Sym2.mem_and_mem_iff fun e => hvw (Subtype.ext e)).1 ⟨hv, hw⟩]
      exact he

/-- The one-skeleton only depends on the simplices with at most two vertices: that of the boundary
of a triangle is the complete graph, like that of the triangle. -/
theorem oneSkeleton_triangle :
    oneSkeleton (PreAbstractSimplicialComplex.skeleton (Fin 3) 1) = ⊤ ∧
      oneSkeleton (PreAbstractSimplicialComplex.skeleton (Fin 3) 2) = ⊤ := by
  constructor <;>
  · ext v w
    rw [adj_iff_pair_mem]
    refine ⟨fun h => h.1, fun h => ⟨h, Finset.insert_nonempty _ _, ?_⟩⟩
    exact Finset.card_le_two.trans (by decide)

/-- Only the vertices of the complex are vertices of the graph: the one-skeleton of a complex with
one vertex is connected, whatever the set `V` is. -/
theorem connected_oneSkeleton_of_faces_eq {v : V} (hK : K.faces = {{v}}) :
    (oneSkeleton K).Connected where
  preconnected u w := by
    have h (u : K.vertices) : u.1 = v :=
      Finset.singleton_injective (hK ▸ u.2 : ({u.1} : Finset V) ∈ ({{v}} : Set (Finset V)))
    rw [Subtype.ext ((h u).trans (h w).symm)]
  nonempty := ⟨⟨v, hK.ge rfl⟩⟩

/-- The two sides of a triangle make a path: its ends are not adjacent. -/
theorem exists_oneSkeleton_not_adj : ∃ (K : PreAbstractSimplicialComplex (Fin 3))
    (v : Fin 3 → K.vertices), Subtype.val ∘ v = id ∧ (oneSkeleton K).Adj (v 0) (v 1) ∧
      (oneSkeleton K).Adj (v 1) (v 2) ∧ ¬ (oneSkeleton K).Adj (v 0) (v 2) := by
  refine ⟨⟨{s | s.Nonempty ∧ ¬ (0 ∈ s ∧ 2 ∈ s)}, fun s hs => ⟨hs.1, fun t hts ht =>
    ⟨ht, fun h => hs.2 ⟨hts h.1, hts h.2⟩⟩⟩⟩, fun i => ⟨i, by simp, ?_⟩, rfl, ?_⟩
  · revert i
    decide
  simp only [adj_iff_pair_mem]
  refine ⟨⟨?_, ⟨0, by simp⟩, by decide⟩, ⟨?_, ⟨1, by simp⟩, by decide⟩, fun h => h.2.2 (by decide)⟩
  · exact fun h => absurd (congrArg Subtype.val h) (by decide)
  · exact fun h => absurd (congrArg Subtype.val h) (by decide)

variable [Fintype V] (K : AbstractSimplicialComplex V)

open Classical in
/-- A vertex as a point of the realisation. -/
noncomputable def vertexPoint (v : V) : K.stdRealization :=
  ⟨Pi.single v 1, Set.mem_iUnion₂.mpr ⟨{v}, K.singleton_mem v, single_mem_stdSimplex ℝ v,
    fun _ hw => Pi.single_eq_of_ne (fun h => hw (Finset.mem_singleton.mpr h)) 1⟩⟩

/-- Two points of one simplex are joined by a path. -/
theorem joined_of_mem_closedFace {s : Finset V} (hs : s ∈ K.faces) {x y : K.stdRealization}
    (hx : x.1 ∈ AbstractSimplicialComplex.closedFace s)
    (hy : y.1 ∈ AbstractSimplicialComplex.closedFace s) : Joined x y := by
  have hc : Convex ℝ (AbstractSimplicialComplex.closedFace s) := by
    refine (convex_stdSimplex ℝ V).inter (s := stdSimplex ℝ V) (t := {x | ∀ i, i ∉ s → x i = 0}) ?_
    intro a ha b hb t u _ _ _ i hi
    simp [ha i hi, hb i hi]
  exact (((hc.isPathConnected ⟨_, hx⟩).joinedIn _ hx _ hy).mono
    (Set.subset_iUnion₂_of_subset s hs subset_rfl)).joined_subtype

/-- The vertices of a simplex are points of it. -/
theorem vertexPoint_mem {s : Finset V} {v : V} (hv : v ∈ s) :
    (vertexPoint K v).1 ∈ AbstractSimplicialComplex.closedFace s := by
  classical
  exact ⟨single_mem_stdSimplex ℝ v, fun w hw => Pi.single_eq_of_ne (fun h : w = v => hw (h ▸ hv)) 1⟩

/-- The graph of a finite simplicial complex is connected exactly when its realisation is. -/
theorem connected_oneSkeleton_iff [Nonempty V] :
    (oneSkeleton K.toPreAbstractSimplicialComplex).Connected ↔ ConnectedSpace K.stdRealization := by
  classical
  constructor
  · intro h
    have hv (v w : K.vertices) : Joined (vertexPoint K v) (vertexPoint K w) := by
      obtain ⟨p⟩ := h.preconnected v w
      induction p with
      | nil => exact Joined.refl _
      | cons h _ ih =>
        obtain ⟨-, s, hs, hv, hw⟩ := h
        exact (joined_of_mem_closedFace K hs (vertexPoint_mem K hv) (vertexPoint_mem K hw)).trans ih
    have hx (x : K.stdRealization) : ∃ v, Joined x (vertexPoint K v) := by
      obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp x.2
      obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs).1
      exact ⟨v, joined_of_mem_closedFace K hs hx (vertexPoint_mem K hv)⟩
    have : PathConnectedSpace K.stdRealization :=
      { nonempty := ⟨vertexPoint K (Classical.arbitrary V)⟩
        joined x y := by
          obtain ⟨v, h1⟩ := hx x
          obtain ⟨w, h2⟩ := hx y
          exact (h1.trans (hv ⟨v, K.singleton_mem v⟩ ⟨w, K.singleton_mem w⟩)).trans h2.symm }
    infer_instance
  · intro h
    have : Nonempty K.vertices := ⟨⟨Classical.arbitrary V, K.singleton_mem _⟩⟩
    refine ⟨fun v w => ?_⟩
    let G := oneSkeleton K.toPreAbstractSimplicialComplex
    let F : K.stdRealization → ℝ := fun x =>
      ∑ u with G.Reachable v ⟨u, K.singleton_mem u⟩, x.1 u
    have hF : Continuous F := by fun_prop
    have h01 (x : K.stdRealization) : F x = 0 ∨ F x = 1 := by
      obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp x.2
      by_cases H : ∃ u ∈ s, G.Reachable v ⟨u, K.singleton_mem u⟩
      · obtain ⟨u, hu, hvu⟩ := H
        refine Or.inr ((Finset.sum_filter_of_ne fun w _ hw => ?_).trans hx.1.2)
        have hws : w ∈ s := not_not.mp fun h => hw (hx.2 w h)
        by_cases e : u = w
        · subst e
          exact hvu
        · exact hvu.trans (SimpleGraph.Adj.reachable
            ⟨fun h => e (congrArg Subtype.val h), s, hs, hu, hws⟩)
      · exact Or.inl (Finset.sum_eq_zero fun w hw => hx.2 w fun hws =>
          H ⟨w, hws, (Finset.mem_filter.mp hw).2⟩)
    have hc : IsClopen {x | F x = 1} := by
      refine ⟨isClosed_eq hF continuous_const, isClosed_compl_iff.mp ?_⟩
      have : {x | F x = 1}ᶜ = {x | F x = 0} := Set.ext fun x =>
        ⟨fun hx => (h01 x).resolve_right hx, fun hx (hx' : F x = 1) =>
          zero_ne_one ((show F x = 0 from hx).symm.trans hx')⟩
      rw [this]
      exact isClosed_eq hF continuous_const
    have hF1 (u : K.vertices) : F (vertexPoint K u) = if G.Reachable v u then 1 else 0 := by
      refine (Finset.sum_filter _ _).trans ((Finset.sum_eq_single u.1 (fun w _ hw => ?_)
        (by simp)).trans ?_)
      · simp [vertexPoint, hw]
      · simp [vertexPoint]
    have hw : vertexPoint K w ∈ {x | F x = 1} := by
      rw [hc.eq_univ ⟨vertexPoint K v, (hF1 v).trans (if_pos (SimpleGraph.Reachable.refl v))⟩]
      trivial
    by_contra hvw
    exact zero_ne_one ((if_neg hvw).symm.trans ((hF1 w).symm.trans hw))

end OneSkeletonSanity

end Published3.SimplicialComplex
