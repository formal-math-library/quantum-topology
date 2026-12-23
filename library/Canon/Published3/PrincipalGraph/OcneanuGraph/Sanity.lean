import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.PrincipalGraph.Haagerup
import Canon.Published3.PrincipalGraph.DualData.Sanity
import Canon.Published3.PrincipalGraph.OcneanuGraph
import Canon.Published3.PrincipalGraph.PerronFrobeniusWeight

/-!
# Tests for Ocneanu's four-partite graph

* the graph pair of the dual subfactor and the four-partite graph are those of
  `Published2.PrincipalGraphPair`;
* every edge of the four-partite graph changes the algebra on one side only, and duality and the
  passage to the dual subfactor are symmetries of this graph;
* the four-partite graph of the Haagerup pair, and the count of paths between opposite corners;
* the same graphs with another duality, for which this count fails;
* the Perron–Frobenius weights of the four-partite graph.
-/

namespace Published3.OcneanuGraphSanity

open GraphPair PointedGraph

universe u

variable {V : Bool → Type u} (Γ : GraphPair V)

open GraphPairSanity in
/-- Comparison. The graph pair of the dual subfactor is that of `PrincipalGraphPair.swap`. -/
theorem isSamePair_exchange {V : Bool → Type} {Γ : GraphPair V}
    {P : Published2.PrincipalGraphPair (V true) (V false)} (h : IsSamePair Γ P) :
    IsSamePair Γ.exchange P.swap := by
  refine ⟨h.2.1, h.1, ?_⟩
  have key (y : Σ s, V s) : (vertexSum y).swap = vertexSum (rename y) := by
    obtain ⟨_ | _, v⟩ := y <;> rfl
  rintro ⟨_ | _, v⟩
  · exact (congrArg Sum.swap (h.2.2 ⟨true, v⟩)).trans (key _)
  · exact (congrArg Sum.swap (h.2.2 ⟨false, v⟩)).trans (key _)

open GraphPairSanity in
/-- Comparison. The four-partite graph consists of the four graphs of
`PrincipalGraphPair.fourGraphs`, which are placed around a square. -/
theorem ocneanuGraph_eq_fourGraphs {V : Bool → Type} {Γ : GraphPair V}
    {P : Published2.PrincipalGraphPair (V true) (V false)} (h : IsSamePair Γ P)
    (d : V true ⊕ V false → ℝ) (hd : ∀ x, 0 < d x) :
    (∀ v v', Γ.ocneanuGraph.adj ⟨true, v⟩ ⟨true, v'⟩ = (P.fourGraphs d hd).upper.adj v v') ∧
      (∀ w w', Γ.ocneanuGraph.adj ⟨false, w⟩ ⟨false, w'⟩ = (P.fourGraphs d hd).lower.adj w w') ∧
        ∀ v w, Γ.ocneanuGraph.adj ⟨true, v⟩ ⟨false, w⟩ =
          Nat.card ((P.fourGraphs d hd).Edge v w) := by
  have key (x y : Σ s, V s) : Γ.edgesBetween x y = P.adj (vertexSum x) (vertexSum y) := by
    obtain ⟨_ | _, v⟩ := x <;> obtain ⟨_ | _, w⟩ := y
    exacts [congrArg (fun G : PointedGraph _ => G.adj v w) h.2.1.symm, rfl, rfl,
      congrArg (fun G : PointedGraph _ => G.adj v w) h.1.symm]
  have hadj (x y : Σ s, V s) : Γ.ocneanuGraph.adj x y = P.adj (vertexSum x) (vertexSum y) +
      P.adj (P.dual (vertexSum x)) (P.dual (vertexSum y)) := by
    rw [h.2.2, h.2.2, ← key, ← key]
    rfl
  refine ⟨fun v v' => ?_, fun w w' => ?_, fun v w => ?_⟩
  · exact (hadj _ _).trans (congrArg (_ + ·) (P.adj_dual_inl_inl v v'))
  · exact (hadj _ _).trans (congrArg (_ + ·) (P.adj_dual_inr_inr w w'))
  · exact (hadj _ _).trans ((Nat.zero_add _).trans (Nat.card_fin _).symm)

/-- Property. The four-partite graph has no edge inside a part: an edge changes either the algebra
on the left or the one on the right, and not both. -/
theorem ocneanuGraph_sides {x y : Σ s, V s} (h : Γ.ocneanuGraph.adj x y ≠ 0) :
    (x.1 = y.1 ∧ (Γ.dual x).1 ≠ (Γ.dual y).1) ∨ (x.1 ≠ y.1 ∧ (Γ.dual x).1 = (Γ.dual y).1) := by
  have hu : ∀ x y, Γ.edgesBetween x y ≠ 0 → x.1 = y.1 ∧ (Γ.dual x).1 ≠ (Γ.dual y).1 := by
    intro x y h
    have h1 : x.1 = y.1 ∧ (Γ.depth x.1 x.2 = Γ.depth y.1 y.2 + 1 ∨
        Γ.depth y.1 y.2 = Γ.depth x.1 x.2 + 1) := by
      obtain ⟨_ | _, v⟩ := x <;> obtain ⟨_ | _, w⟩ := y
      exacts [⟨rfl, Γ.depth_adj _ v w h⟩, absurd rfl h, absurd rfl h, ⟨rfl, Γ.depth_adj _ v w h⟩]
    refine ⟨h1.1, fun h2 => ?_⟩
    have h3 : Even (Γ.depth x.1 x.2) ↔ Even (Γ.depth y.1 y.2) := by
      rw [← Γ.dual_fst x, ← Γ.dual_fst y, h2, h1.1]
    rcases h1.2 with h4 | h4 <;> rw [h4, Nat.even_add_one] at h3
    · exact not_iff_self h3
    · exact iff_not_self h3
  have h' : Γ.edgesBetween x y ≠ 0 ∨ Γ.edgesBetween (Γ.dual x) (Γ.dual y) ≠ 0 := by
    by_contra! hc
    exact h (Nat.add_eq_zero_iff.2 hc)
  rcases h' with h | h
  · exact .inl (hu x y h)
  · have := hu _ _ h
    rw [Γ.dual_dual, Γ.dual_dual] at this
    exact .inr this.symm

/-- Property. Duality is a symmetry of the four-partite graph. -/
theorem ocneanuGraph_dual (x y : Σ s, V s) :
    Γ.ocneanuGraph.adj (Γ.dual x) (Γ.dual y) = Γ.ocneanuGraph.adj x y := by
  simp only [ocneanuGraph, Γ.dual_dual, add_comm]

/-- Property. The dual subfactor has the same four-partite graph, with another base vertex. -/
theorem ocneanuGraph_exchange (x y : Σ s, V s) :
    Γ.exchange.ocneanuGraph.adj (rename x) (rename y) = Γ.ocneanuGraph.adj x y := by
  have h : ∀ x y, Γ.exchange.edgesBetween (rename x) (rename y) = Γ.edgesBetween x y := by
    rintro ⟨_ | _, v⟩ ⟨_ | _, w⟩ <;> rfl
  have h' : ∀ x, Γ.exchange.dual (rename x) = rename (Γ.dual x) := by
    rintro ⟨_ | _, v⟩ <;> rfl
  simp only [ocneanuGraph, h, h']

/-- The duality on the vertices of the Haagerup pair that exchanges the vertices of odd depth of
the two graphs and takes the two ends `6` and `9` of the first graph to `s` and `t`. -/
def haagerupDuality (s t : Fin 10) (x : Σ s, Fin (cond s 9 7 + 1)) : Σ s, Fin (cond s 9 7 + 1) :=
  match x with
  | ⟨true, v⟩ => ![⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 2⟩, ⟨false, 3⟩, ⟨true, 4⟩, ⟨false, 6⟩, ⟨true, s⟩,
      ⟨true, 7⟩, ⟨false, 7⟩, ⟨true, t⟩] v
  | ⟨false, v⟩ => ![⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 2⟩, ⟨true, 3⟩, ⟨false, 4⟩, ⟨false, 5⟩, ⟨true, 5⟩,
      ⟨true, 8⟩] v

/-- Example. The Haagerup pair with its duality data: the two ends of the first graph are dual to
each other. -/
def haagerupPair : GraphPair fun s => Fin (cond s 9 7 + 1) where
  graph
    | true => haagerup
    | false => haagerupDual
  depth
    | true => ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6]
    | false => ![0, 1, 2, 3, 4, 4, 5, 5]
  dual := haagerupDuality 9 6
  depth_eq_zero := by decide
  depth_adj := by decide
  exists_lower := by decide
  dual_dual := by decide
  depth_dual := by decide
  dual_fst := by decide

/-- The same two graphs with self-dual ends. -/
def wrongHaagerupPair : GraphPair fun s => Fin (cond s 9 7 + 1) where
  __ := haagerupPair
  dual := haagerupDuality 6 9
  dual_dual := by decide
  depth_dual := by decide
  dual_fst := by decide

/-- The neighbours of the vertices of odd depth in the four-partite graph of the Haagerup pair,
where `s` and `t` are the ends of the first graph, in the order in which they belong to the last
two. -/
def haagerupNeighbours (s t : Fin 10) : Fin 4 → Finset (Σ s, Fin (cond s 9 7 + 1)) :=
  ![{⟨true, 0⟩, ⟨true, 2⟩, ⟨false, 0⟩, ⟨false, 2⟩},
    {⟨true, 2⟩, ⟨true, 4⟩, ⟨true, 7⟩, ⟨false, 2⟩, ⟨false, 4⟩, ⟨false, 5⟩},
    {⟨true, 4⟩, ⟨true, s⟩, ⟨false, 4⟩}, {⟨true, 7⟩, ⟨true, t⟩, ⟨false, 4⟩}]

/-- Value. The four-partite graph of the Haagerup pair, as in the picture on pages 10 and 11 of the
source. -/
theorem ocneanuGraph_haagerupPair (q : Fin 4) (x : Σ s, Fin (cond s 9 7 + 1)) :
    haagerupPair.ocneanuGraph.adj ⟨true, ![1, 3, 5, 8] q⟩ x =
        (if x ∈ haagerupNeighbours 6 9 q then 1 else 0) ∧
      haagerupPair.ocneanuGraph.adj ⟨false, ![1, 3, 6, 7] q⟩ x =
        if x ∈ haagerupNeighbours 9 6 q then 1 else 0 := by
  revert q x
  decide

/-- The number of paths of two edges from `x` to `y` in the four-partite graph through a vertex of
the first graph or, for `b = false`, of the second. -/
def paths (Γ : GraphPair fun s => Fin (cond s 9 7 + 1)) (b : Bool)
    (x y : Σ s, Fin (cond s 9 7 + 1)) : ℕ :=
  ∑ v, Γ.ocneanuGraph.adj x ⟨b, v⟩ * Γ.ocneanuGraph.adj ⟨b, v⟩ y

/-- Value. In the four-partite graph of the Haagerup pair, the two ways from a corner to the
opposite one have the same number of paths between any two vertices. -/
theorem paths_haagerupPair : ∀ x y : Σ s, Fin (cond s 9 7 + 1), x.1 ≠ y.1 →
    (haagerupPair.dual x).1 ≠ (haagerupPair.dual y).1 →
    paths haagerupPair true x y = paths haagerupPair false x y := by
  decide +kernel

/-- Non-example. With self-dual ends this fails, so no subfactor has these data. -/
theorem paths_wrongHaagerupPair :
    paths wrongHaagerupPair true ⟨true, 5⟩ ⟨false, 7⟩ ≠
      paths wrongHaagerupPair false ⟨true, 5⟩ ⟨false, 7⟩ := by
  decide +kernel

/-- Property. Weights of the two graphs that agree on dual vertices are weights of the four-partite
graph, with twice the eigenvalue. -/
theorem isPerronFrobeniusWeight_ocneanuGraph [∀ s, Fintype (V s)] {β : ℝ} {μ : (Σ s, V s) → ℝ}
    (h : ∀ s, IsPerronFrobeniusWeight (Γ.graph s) β fun v => μ ⟨s, v⟩)
    (hμ : ∀ x, μ (Γ.dual x) = μ x) : IsPerronFrobeniusWeight Γ.ocneanuGraph (2 * β) μ := by
  have hu : ∀ x, ∑ y, (Γ.edgesBetween x y : ℝ) * μ y = β * μ x := by
    rintro ⟨_ | _, v⟩ <;> rw [Fintype.sum_sigma, Fintype.sum_bool]
    · simpa [edgesBetween] using (h false).2.2 v
    · simpa [edgesBetween] using (h true).2.2 v
  have hd : Function.Involutive Γ.dual := Γ.dual_dual
  refine ⟨(h true).1, fun x => (h x.1).2.1 x.2, fun x => ?_⟩
  have h2 : ∑ y, (Γ.edgesBetween (Γ.dual x) (Γ.dual y) : ℝ) * μ y = β * μ x := by
    rw [← hμ x, ← hu]
    exact Fintype.sum_equiv hd.toPerm _ _ fun y => by rw [hd.coe_toPerm, hμ]
  simp only [ocneanuGraph, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [hu, h2, two_mul, add_mul]

end Published3.OcneanuGraphSanity
