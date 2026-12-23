import Canon.PrincipalGraph.Pointed
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for pointed graphs

Symmetry of the edge count, the equivalence-relation laws of `PointedGraph.Isomorphic`, its
agreement with Mathlib's isomorphisms of simple graphs, invariants that separate pointed graphs,
and two examples taken from subfactor theory: the Dynkin diagrams `Aₙ` with their possible base
points, and a graph with a double edge.
-/

namespace PointedGraph

universe u v w

variable {V : Type u} {W : Type v} {X : Type w}

/-! ### The structure -/

/-- The adjacency matrix of a pointed graph is symmetric, in Mathlib's sense. -/
theorem isSymm_of_adj (G : PointedGraph V) : (Matrix.of G.adj).IsSymm :=
  Matrix.IsSymm.ext fun v w => G.adj_comm w v

/-- A matrix that counts an edge in one direction only is the edge count of no pointed graph. -/
theorem not_exists_adj_eq_directed :
    ¬ ∃ G : PointedGraph (Fin 2), G.adj 0 1 = 1 ∧ G.adj 1 0 = 0 := by
  rintro ⟨G, h, h'⟩
  have := G.adj_comm 0 1
  omega

/-- Every symmetric matrix of natural numbers and every vertex give a pointed graph. -/
theorem exists_adj_eq_of_isSymm (A : Matrix V V ℕ) (hA : A.IsSymm) (b : V) :
    ∃ G : PointedGraph V, Matrix.of G.adj = A ∧ G.base = b :=
  ⟨⟨A, fun v w => hA.apply w v, b⟩, rfl, rfl⟩

/-! ### Simple graphs as pointed graphs -/

/-- In the pointed graph of a simple graph, adjacent vertices are joined by one edge and the
others by none. -/
theorem ofSimpleGraph_adj (G : SimpleGraph V) [DecidableRel G.Adj] (b v w : V) :
    (ofSimpleGraph G b).adj v w = if G.Adj v w then 1 else 0 :=
  rfl

/-- The chosen vertex is the base vertex. -/
theorem ofSimpleGraph_base (G : SimpleGraph V) [DecidableRel G.Adj] (b : V) :
    (ofSimpleGraph G b).base = b :=
  rfl

/-- The pointed graph of a simple graph has no loops. -/
theorem ofSimpleGraph_adj_self (G : SimpleGraph V) [DecidableRel G.Adj] (b v : V) :
    (ofSimpleGraph G b).adj v v = 0 := by
  simp [ofSimpleGraph]

/-! ### Isomorphism is an equivalence relation -/

/-- Every pointed graph is isomorphic to itself. -/
theorem isomorphic_refl (G : PointedGraph V) : G.Isomorphic G :=
  ⟨Equiv.refl V, rfl, fun _ _ => rfl⟩

/-- Isomorphism of pointed graphs is symmetric. -/
theorem isomorphic_symm {G : PointedGraph V} {H : PointedGraph W} (h : G.Isomorphic H) :
    H.Isomorphic G := by
  obtain ⟨e, hb, he⟩ := h
  refine ⟨e.symm, by simp [← hb], fun v w => ?_⟩
  simpa using (he (e.symm v) (e.symm w)).symm

/-- Isomorphism of pointed graphs is transitive. -/
theorem isomorphic_trans {G : PointedGraph V} {H : PointedGraph W} {K : PointedGraph X}
    (h : G.Isomorphic H) (h' : H.Isomorphic K) : G.Isomorphic K := by
  obtain ⟨e, hb, he⟩ := h
  obtain ⟨f, hb', hf⟩ := h'
  exact ⟨e.trans f, by simp [hb, hb'], fun v w => by simp [hf, he]⟩

/-! ### Agreement with Mathlib -/

/-- For simple graphs with chosen vertices, being isomorphic as pointed graphs means that some
isomorphism of graphs, in Mathlib's sense, carries one chosen vertex to the other. -/
theorem ofSimpleGraph_isomorphic_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (a : V) (b : W) :
    (ofSimpleGraph G a).Isomorphic (ofSimpleGraph H b) ↔ ∃ φ : G ≃g H, φ a = b := by
  constructor
  · rintro ⟨e, hb, he⟩
    refine ⟨⟨e, ?_⟩, hb⟩
    intro v w
    have := he v w
    simp only [ofSimpleGraph_adj] at this
    by_cases h1 : G.Adj v w <;> by_cases h2 : H.Adj (e v) (e w) <;> simp_all
  · rintro ⟨φ, hb⟩
    refine ⟨φ.toEquiv, hb, fun v w => ?_⟩
    simp only [ofSimpleGraph_adj]
    have := φ.map_rel_iff (a := v) (b := w)
    by_cases h1 : G.Adj v w <;> simp_all

/-! ### Invariants -/

/-- Isomorphic pointed graphs have the same number of vertices. -/
theorem Isomorphic.card_eq [Fintype V] [Fintype W] {G : PointedGraph V} {H : PointedGraph W}
    (h : G.Isomorphic H) : Fintype.card V = Fintype.card W := by
  obtain ⟨e, -, -⟩ := h
  exact Fintype.card_congr e

/-- Isomorphic pointed graphs have base vertices of the same degree. -/
theorem Isomorphic.sum_adj_base_eq [Fintype V] [Fintype W] {G : PointedGraph V}
    {H : PointedGraph W} (h : G.Isomorphic H) :
    ∑ v, G.adj G.base v = ∑ w, H.adj H.base w := by
  obtain ⟨e, hb, he⟩ := h
  rw [← hb, ← e.sum_comp]
  exact Finset.sum_congr rfl fun v _ => (he G.base v).symm

/-- Isomorphic pointed graphs have the same number of edges, each counted from both ends. -/
theorem Isomorphic.sum_adj_eq [Fintype V] [Fintype W] {G : PointedGraph V} {H : PointedGraph W}
    (h : G.Isomorphic H) : ∑ v, ∑ v', G.adj v v' = ∑ w, ∑ w', H.adj w w' := by
  obtain ⟨e, -, he⟩ := h
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun v' _ => (he v v').symm

/-- An isomorphism of pointed graphs is determined by a bijection: the edge counts of the second
graph are those of the first, read through the bijection. -/
theorem Isomorphic.exists_adj_eq_reindex {G : PointedGraph V} {H : PointedGraph W}
    (h : G.Isomorphic H) :
    ∃ e : V ≃ W, Matrix.of H.adj = Matrix.reindex e e (Matrix.of G.adj) ∧ H.base = e G.base := by
  obtain ⟨e, hb, he⟩ := h
  refine ⟨e, ?_, hb.symm⟩
  ext w w'
  simpa using he (e.symm w) (e.symm w')

/-! ### The Dynkin diagrams `Aₙ` and their base points -/

/-- The path `0 - 1 - ⋯ - (n - 1)`, pointed at the vertex `b`. Pointed at an end it is the Dynkin
diagram `Aₙ` as it occurs as a principal graph in index less than `4`. -/
def dynkinA (n : ℕ) (b : Fin n) : PointedGraph (Fin n) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin n => v.val + 1 = w.val) b

/-- In `A₃` the end vertex `0` has one neighbour, the middle vertex. -/
theorem dynkinA_three_adj_zero : ∀ b v, (dynkinA 3 b).adj 0 v = if v = 1 then 1 else 0 := by
  decide

/-- `A₄` has three edges, each counted from both ends. -/
theorem dynkinA_four_sum_adj : ∑ v, ∑ w, (dynkinA 4 0).adj v w = 6 := by
  decide

/-- The two ends of `A₃` give isomorphic pointed graphs: reflect the path. -/
theorem dynkinA_three_zero_isomorphic_two : (dynkinA 3 0).Isomorphic (dynkinA 3 2) :=
  ⟨Fin.revPerm, by decide, by decide⟩

/-- Pointed at an end and pointed at the middle, `A₃` gives pointed graphs that are not
isomorphic, although the underlying graph is the same. -/
theorem not_dynkinA_three_zero_isomorphic_one : ¬ (dynkinA 3 0).Isomorphic (dynkinA 3 1) := by
  intro h
  have := h.sum_adj_base_eq
  exact absurd this (by decide)

/-- Without its base point, `A₃` is one graph: the edge counts do not depend on `b`. -/
theorem dynkinA_three_adj_eq (b b' : Fin 3) : (dynkinA 3 b).adj = (dynkinA 3 b').adj :=
  rfl

/-- `A₃` is not isomorphic to `A₄`, although it embeds in it. -/
theorem not_dynkinA_three_isomorphic_four : ¬ (dynkinA 3 0).Isomorphic (dynkinA 4 0) := by
  intro h
  have := h.card_eq
  exact absurd this (by decide)

/-- `A₃` is not isomorphic to the triangle, although a bijection of the vertices carries each
edge of the path to an edge of the triangle. -/
theorem not_dynkinA_three_isomorphic_top :
    ¬ (dynkinA 3 0).Isomorphic (ofSimpleGraph (⊤ : SimpleGraph (Fin 3)) 0) := by
  intro h
  have := h.sum_adj_eq
  exact absurd this (by decide)

/-! ### A graph with a double edge

For a subfactor given by an outer action of the symmetric group on three letters, the dual
principal graph has one odd vertex, joined to the three even vertices that stand for the
irreducible representations, with as many edges as the dimension of the representation. -/

/-- The pointed graph on four vertices in which the vertex `0` is joined to `1` and to `2` by one
edge each and to `3` by two edges, pointed at `1`. -/
def doubleEdgeStar : PointedGraph (Fin 4) where
  adj v w := if v = 0 then ![0, 1, 1, 2] w else if w = 0 then ![0, 1, 1, 2] v else 0
  adj_comm := by decide
  base := 1

/-- The vertices `0` and `3` are joined by two edges. -/
theorem doubleEdgeStar_adj_zero_three : doubleEdgeStar.adj 0 3 = 2 := by
  decide

/-- The squares of the edge counts at the odd vertex add up to `6`, the order of the group. -/
theorem doubleEdgeStar_sum_sq : ∑ v, doubleEdgeStar.adj 0 v ^ 2 = 6 := by
  decide

/-- A graph with a double edge is isomorphic to no pointed graph that comes from a simple
graph. -/
theorem not_doubleEdgeStar_isomorphic_ofSimpleGraph (G : SimpleGraph W) [DecidableRel G.Adj]
    (b : W) : ¬ doubleEdgeStar.Isomorphic (ofSimpleGraph G b) := by
  rintro ⟨e, -, he⟩
  have := he 0 3
  rw [doubleEdgeStar_adj_zero_three, ofSimpleGraph_adj] at this
  split_ifs at this
  omega

/-- In particular the graph is not isomorphic to the star with three simple edges, which has
the same adjacent pairs. -/
theorem not_doubleEdgeStar_isomorphic_star :
    ¬ doubleEdgeStar.Isomorphic
      (ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 4 => v = 0 ∧ w ≠ 0) 1) :=
  not_doubleEdgeStar_isomorphic_ofSimpleGraph _ _

/-- Exchanging the two simple edges is an isomorphism that moves the base point: pointed at `1`
and pointed at `2`, the graph is the same up to isomorphism. -/
theorem doubleEdgeStar_isomorphic_swap :
    doubleEdgeStar.Isomorphic { doubleEdgeStar with base := 2 } :=
  ⟨Equiv.swap 1 2, by decide, by decide⟩

/-- Pointed at the end of the double edge, the graph is not isomorphic to `doubleEdgeStar`: the
base vertices have degrees `2` and `1`. -/
theorem not_doubleEdgeStar_isomorphic_base_three :
    ¬ doubleEdgeStar.Isomorphic { doubleEdgeStar with base := 3 } := by
  intro h
  have := h.sum_adj_base_eq
  exact absurd this (by decide)

end PointedGraph
