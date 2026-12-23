import Canon.PrincipalGraph.Dynkin
import Canon.PrincipalGraph.Pointed.Sanity
import Canon.Subfactor.FactorPrincipalGraph.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Int.SuccPred
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Linarith

/-!
# Tests for the Dynkin diagrams as pointed graphs

* Isomorphism of underlying graphs is an equivalence relation, follows from isomorphism of pointed
  graphs, ignores the base vertex and sees multiple edges.
* Connectedness: every diagram is connected; two vertices without edges are not.
* The diagrams: lists of edges in small cases, vertices and edges counted, the positions of the
  base vertices, coincidences and non-coincidences between small members of the families.
* The extended diagrams have a positive vector, equal to `1` at the base vertex, whose sum over
  the neighbours of each vertex is twice its value there.
* The paths and cycles are Mathlib's path graphs, cycle graphs and Hasse diagrams.
* Subfactors: in index one the principal graph is `A₂`, and a hyperfinite subfactor of index two
  has `A₃`, pointed at an end; a subfactor of index three has `A₅`.
-/

namespace PointedGraph

universe u v w

variable {V : Type u} {W : Type v} {X : Type w}

/-! ### Isomorphism of underlying graphs -/

/-- Every graph has the same underlying graph as itself. -/
theorem UnderlyingIsomorphic.refl (G : PointedGraph V) : G.UnderlyingIsomorphic G :=
  ⟨Equiv.refl V, fun _ _ => rfl⟩

/-- The relation is symmetric. -/
theorem UnderlyingIsomorphic.symm {G : PointedGraph V} {H : PointedGraph W}
    (h : G.UnderlyingIsomorphic H) : H.UnderlyingIsomorphic G := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun v w => by simpa using (he (e.symm v) (e.symm w)).symm⟩

/-- The relation is transitive. -/
theorem UnderlyingIsomorphic.trans {G : PointedGraph V} {H : PointedGraph W} {K : PointedGraph X}
    (h : G.UnderlyingIsomorphic H) (h' : H.UnderlyingIsomorphic K) : G.UnderlyingIsomorphic K := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun v w => by simp [he', he]⟩

/-- Isomorphic pointed graphs have isomorphic underlying graphs. -/
theorem Isomorphic.underlyingIsomorphic {G : PointedGraph V} {H : PointedGraph W}
    (h : G.Isomorphic H) : G.UnderlyingIsomorphic H :=
  let ⟨e, _, he⟩ := h; ⟨e, he⟩

/-- Only the base vertices are forgotten: pointed graphs are isomorphic exactly when a bijection
for the underlying graphs moves one base vertex to the other. -/
theorem isomorphic_iff_underlying {G : PointedGraph V} {H : PointedGraph W} :
    G.Isomorphic H ↔
      ∃ e : V ≃ W, (∀ v w, H.adj (e v) (e w) = G.adj v w) ∧ e G.base = H.base :=
  ⟨fun ⟨e, hb, he⟩ => ⟨e, he, hb⟩, fun ⟨e, he, hb⟩ => ⟨e, hb, he⟩⟩

/-- Moving the base vertex keeps the underlying graph. -/
theorem underlyingIsomorphic_base (G : PointedGraph V) (b : V) :
    G.UnderlyingIsomorphic { G with base := b } :=
  ⟨Equiv.refl V, fun _ _ => rfl⟩

/-- `A₃` pointed at the middle has the underlying graph of `A₃` and is another pointed graph. -/
theorem underlyingIsomorphic_not_isomorphic :
    (dynkinTypeA 3).UnderlyingIsomorphic { dynkinTypeA 3 with base := 1 } ∧
      ¬ (dynkinTypeA 3).Isomorphic { dynkinTypeA 3 with base := 1 } :=
  ⟨underlyingIsomorphic_base _ _, fun h => absurd h.sum_adj_base_eq (by decide)⟩

/-- Graphs with different numbers of vertices are not isomorphic. -/
theorem not_dynkinTypeA_two_underlyingIsomorphic_three :
    ¬ (dynkinTypeA 2).UnderlyingIsomorphic (dynkinTypeA 3) := by
  rintro ⟨e, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

/-- Multiple edges count: a double edge is no single edge. -/
theorem not_affineDynkinA_one_underlyingIsomorphic :
    ¬ (affineDynkinA 1).UnderlyingIsomorphic (dynkinTypeA 2) := by
  rintro ⟨e, he⟩
  revert he
  revert e
  decide

/-- The edges are compared in both directions: a path is no triangle. -/
theorem not_dynkinTypeA_three_underlyingIsomorphic_cycle :
    ¬ (dynkinTypeA 3).UnderlyingIsomorphic (affineDynkinA 2) ∧
      ¬ (affineDynkinA 2).UnderlyingIsomorphic (dynkinTypeA 3) := by
  have h : ∀ e : Fin 3 ≃ Fin 3,
      ¬ ∀ v w, (affineDynkinA 2).adj (e v) (e w) = (dynkinTypeA 3).adj v w := by decide
  exact ⟨fun ⟨e, he⟩ => h e he, fun hh => let ⟨e, he⟩ := hh.symm; h e he⟩

/-! ### Connectedness -/

/-- A graph is connected when every vertex but one has a neighbour of smaller rank. -/
theorem isConnected_of_rank (G : PointedGraph V) (r : V) (f : V → ℕ)
    (h : ∀ v, v ≠ r → ∃ w, G.adj v w ≠ 0 ∧ f w < f v) : G.IsConnected := by
  have key : ∀ k v, f v ≤ k →
      (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Reachable v r := by
    intro k
    induction k with
    | zero =>
      intro v hv
      by_cases hr : v = r
      · subst hr; rfl
      · obtain ⟨w, -, hw⟩ := h v hr
        omega
    | succ k ih =>
      intro v hv
      by_cases hr : v = r
      · subst hr; rfl
      · obtain ⟨w, hadj, hw⟩ := h v hr
        have hne : v ≠ w := fun e => by subst e; omega
        exact (SimpleGraph.Adj.reachable
          (show (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Adj v w from
            ⟨hne, Or.inl hadj⟩)).trans (ih w (by omega))
  exact (SimpleGraph.connected_iff _).2
    ⟨fun v w => (key _ v le_rfl).trans (key _ w le_rfl).symm, ⟨r⟩⟩

/-- An edge between two different vertices gives a chain between them in either direction. -/
theorem isConnected_dynkinTypeA_two : (dynkinTypeA 2).IsConnected :=
  isConnected_of_rank _ 0 Fin.val (by decide)

/-- Two vertices without edges are not connected, whatever the loops. -/
theorem not_isConnected_two_points :
    ¬ (⟨fun v w : Fin 2 => if v = w then 1 else 0, by decide, 0⟩ : PointedGraph (Fin 2)).IsConnected
    := by
  rintro ⟨h, -⟩
  obtain ⟨p⟩ := h 0 1
  cases p with
  | cons hadj _ =>
    obtain ⟨hne, h | h⟩ := hadj <;> simp_all

/-- Two edges without a common vertex do not make a connected graph. -/
theorem not_isConnected_two_edges :
    ¬ (⟨fun v w : Fin 4 => if v.val / 2 = w.val / 2 ∧ v ≠ w then 1 else 0, by decide, 0⟩ :
      PointedGraph (Fin 4)).IsConnected := by
  rintro ⟨h, -⟩
  obtain ⟨p⟩ := h 0 2
  have key : ∀ {a b : Fin 4}, (SimpleGraph.fromRel fun v w : Fin 4 =>
      (if v.val / 2 = w.val / 2 ∧ v ≠ w then 1 else 0) ≠ 0).Walk a b → a.val / 2 = b.val / 2 := by
    intro a b q
    induction q with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨-, hh | hh⟩ := hadj <;> simp only [ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hh <;> omega
  exact absurd (key p) (by decide)

/-! ### The finite diagrams -/

/-- `A₅` is the path on five vertices with these four edges, pointed at the end `0`. -/
theorem dynkinTypeA_five :
    (dynkinTypeA 5).base = 0 ∧ ∀ v w : Fin 5, (dynkinTypeA 5).adj v w =
      if (v.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)]
      then 1 else 0 := by
  decide

/-- `A₁` is one vertex without edges, `A₂` a single edge. -/
theorem dynkinTypeA_one_two : (dynkinTypeA 1).adj 0 0 = 0 ∧ (dynkinTypeA 2).adj 0 1 = 1 := by
  decide

/-- `Aₙ` has `n` vertices for `n ≥ 1`. -/
theorem card_dynkinTypeA {n : ℕ} (hn : 1 ≤ n) : Fintype.card (Fin (n - 1 + 1)) = n := by
  simp; omega

/-- Consecutive vertices of `Aₙ` are joined by one edge and no others. -/
theorem dynkinTypeA_adj_eq_one_iff (n : ℕ) (v w : Fin (n - 1 + 1)) :
    (dynkinTypeA n).adj v w = 1 ↔ (v.val = w.val + 1 ∨ w.val = v.val + 1) := by
  simp only [dynkinTypeA, ofSimpleGraph_adj, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff,
    ite_eq_left_iff, zero_ne_one]
  constructor <;> intro h
  · by_cases hv : ¬v.val = w.val ∧ (v.val + 1 = w.val ∨ w.val + 1 = v.val)
    · omega
    · exact (h hv).elim
  · omega

/-- Every `Aₙ` is connected. -/
theorem isConnected_dynkinTypeA (n : ℕ) : (dynkinTypeA n).IsConnected := by
  refine isConnected_of_rank _ 0 Fin.val fun v hv => ?_
  have hv' : 0 < v.val := Nat.pos_of_ne_zero fun h => hv (Fin.ext h)
  refine ⟨⟨v.val - 1, by omega⟩, ?_, by dsimp only; omega⟩
  rw [(dynkinTypeA_adj_eq_one_iff n v _).2 (Or.inl (by dsimp only; omega))]
  exact one_ne_zero

/-- `D₄` is the star with three rays, pointed at an end. -/
theorem dynkinTypeD_four :
    (dynkinTypeD 4).base = 0 ∧ ∀ v w : Fin 4, (dynkinTypeD 4).adj v w =
      if (v.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (1, 3), (3, 1)] then 1 else 0 := by
  decide

/-- `D₆`: the path `0 - 1 - 2 - 3 - 4` and the edge `3 - 5`, pointed at `0`, three edges away from
the branch vertex. -/
theorem dynkinTypeD_six :
    (dynkinTypeD 6).base = 0 ∧ ∀ v w : Fin 6, (dynkinTypeD 6).adj v w =
      if (v.val, w.val) ∈
        [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (3, 5), (5, 3)]
      then 1 else 0 := by
  decide

/-- `Dₙ` has `n` vertices for `n ≥ 3`. -/
theorem card_dynkinTypeD {n : ℕ} (hn : 3 ≤ n) : Fintype.card (Fin (n - 3 + 1 + 1 + 1)) = n := by
  simp; omega

/-- The further vertex of `Dₙ` hangs at the second vertex from the end of the path that is
opposite to the base vertex. -/
theorem dynkinTypeD_adj_last {n : ℕ} (hn : 4 ≤ n) :
    (dynkinTypeD n).adj ⟨n - 1, by omega⟩ ⟨n - 3, by omega⟩ = 1 ∧
      (dynkinTypeD n).adj ⟨n - 2, by omega⟩ ⟨n - 3, by omega⟩ = 1 ∧
      (dynkinTypeD n).adj ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = 0 := by
  simp only [dynkinTypeD, threeArmTree, ofSimpleGraph_adj, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff]
  simp only [true_and, ite_eq_left_iff, ite_eq_right_iff, zero_ne_one, one_ne_zero]
  omega

/-- Every `Dₙ` is connected. -/
theorem isConnected_dynkinTypeD (n : ℕ) : (dynkinTypeD n).IsConnected := by
  refine isConnected_of_rank _ 0 Fin.val fun v hv => ?_
  have hv' : 0 < v.val := Nat.pos_of_ne_zero fun h => hv (Fin.ext h)
  have hvn := v.isLt
  refine ⟨⟨if v.val = n - 3 + 1 + 1 then n - 3 else v.val - 1, by split_ifs <;> omega⟩, ?_,
    by dsimp only; split_ifs <;> omega⟩
  simp only [dynkinTypeD, threeArmTree, ofSimpleGraph_adj, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  split_ifs <;> omega

/-- The three ends of `D₄` are equivalent. -/
theorem dynkinTypeD_four_ends :
    (dynkinTypeD 4).Isomorphic { dynkinTypeD 4 with base := ⟨2, by omega⟩ } ∧
      (dynkinTypeD 4).Isomorphic { dynkinTypeD 4 with base := ⟨3, by omega⟩ } :=
  ⟨⟨Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩, by decide, by decide⟩,
    ⟨Equiv.swap ⟨0, by omega⟩ ⟨3, by omega⟩, by decide, by decide⟩⟩

/-- `E₆`: the path `0 - 1 - 2 - 3 - 4` and the edge `2 - 5`, pointed at `0`. -/
theorem dynkinTypeE_six :
    (dynkinTypeE 6).base = 0 ∧ ∀ v w : Fin 6, (dynkinTypeE 6).adj v w =
      if (v.val, w.val) ∈
        [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (2, 5), (5, 2)]
      then 1 else 0 := by
  decide

/-- `E₇`: the path `0 - ⋯ - 5` and the edge `3 - 6`, pointed at `0`, the end of the longest arm. -/
theorem dynkinTypeE_seven :
    (dynkinTypeE 7).base = 0 ∧ ∀ v w : Fin 7, (dynkinTypeE 7).adj v w =
      if (v.val, w.val) ∈
        [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 4),
          (3, 6), (6, 3)]
      then 1 else 0 := by
  decide

/-- `E₈`: the path `0 - ⋯ - 6` and the edge `4 - 7`, pointed at `0`, the end of the longest arm. -/
theorem dynkinTypeE_eight :
    (dynkinTypeE 8).base = 0 ∧ ∀ v w : Fin 8, (dynkinTypeE 8).adj v w =
      if (v.val, w.val) ∈
        [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 4),
          (5, 6), (6, 5), (4, 7), (7, 4)]
      then 1 else 0 := by
  decide

/-- Both ends of the long arms of `E₆` give the same pointed graph. -/
theorem dynkinTypeE_six_ends :
    (dynkinTypeE 6).Isomorphic { dynkinTypeE 6 with base := ⟨4, by omega⟩ } :=
  ⟨(Equiv.swap (⟨0, by omega⟩ : Fin 6) ⟨4, by omega⟩).trans
    (Equiv.swap ⟨1, by omega⟩ ⟨3, by omega⟩), by decide, by decide⟩

/-- `E₆`, `E₇` and `E₈` are connected. -/
theorem isConnected_dynkinTypeE :
    (dynkinTypeE 6).IsConnected ∧ (dynkinTypeE 7).IsConnected ∧ (dynkinTypeE 8).IsConnected :=
  ⟨isConnected_of_rank _ 0 Fin.val (by decide), isConnected_of_rank _ 0 Fin.val (by decide),
    isConnected_of_rank _ 0 Fin.val (by decide)⟩

/-- `E₆` has one vertex with three neighbours and three with one neighbour; it is neither `D₆`
nor `A₆`. -/
theorem not_dynkinTypeE_six_underlyingIsomorphic :
    ¬ (dynkinTypeE 6).UnderlyingIsomorphic (dynkinTypeA 6) := by
  rintro ⟨e, he⟩
  have hdeg : ∀ w : Fin 6, ∑ v, (dynkinTypeA 6).adj w v ≤ 2 := by decide
  have h3 : (∑ v, (dynkinTypeE 6).adj (⟨2, by omega⟩ : Fin 6) v) = 3 := by decide
  have h2 := hdeg (e ⟨2, by omega⟩)
  rw [← e.sum_comp] at h2
  simp only [he] at h2
  exact absurd (h3.symm.trans_le h2) (by decide)

/-- On `E₆`, `E₇` and `E₈` a positive vector is sent by the adjacency matrix to at most twice
itself, with strict inequality somewhere: these graphs are below the extended ones. -/
theorem dynkinTypeE_subeigenvector :
    (∀ v : Fin 6, ∑ w, (dynkinTypeE 6).adj v w * ![1, 2, 3, 2, 1, 2] w ≤
        2 * ![1, 2, 3, 2, 1, 2] v) ∧
      (∑ w, (dynkinTypeE 6).adj (⟨5, by omega⟩ : Fin 6) w * ![1, 2, 3, 2, 1, 2] w <
        2 * ![1, 2, 3, 2, 1, 2] (5 : Fin 6)) ∧
      (∀ v : Fin 7, ∑ w, (dynkinTypeE 7).adj v w * ![1, 2, 3, 4, 3, 2, 2] w ≤
        2 * ![1, 2, 3, 4, 3, 2, 2] v) ∧
      ∀ v : Fin 8, ∑ w, (dynkinTypeE 8).adj v w * ![2, 3, 4, 5, 6, 4, 2, 3] w ≤
        2 * ![2, 3, 4, 5, 6, 4, 2, 3] v := by
  decide

/-! ### The extended diagrams -/

/-- The extended diagram of type `A` on two vertices is a double edge. -/
theorem affineDynkinA_one : ∀ v w, (affineDynkinA 1).adj v w = if v = w then 0 else 2 := by
  decide

/-- On four vertices it is the square, pointed at `0`. -/
theorem affineDynkinA_three :
    (affineDynkinA 3).base = 0 ∧ ∀ v w : Fin 4, (affineDynkinA 3).adj v w =
      if (v.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 0), (0, 3)]
      then 1 else 0 := by
  decide

/-- In a cycle of any size every vertex has two edges: the constant vector has eigenvalue `2`. -/
theorem affineDynkinA_sum_adj (n : ℕ) (v : Fin (n + 1)) :
    ∑ w, (affineDynkinA n).adj v w = 2 := by
  have h : ∀ w, (v = w + 1) ↔ w = v - 1 := fun w => eq_comm.trans eq_sub_iff_add_eq.symm
  simp [affineDynkinA, Finset.sum_add_distrib, h]

/-- Every extended diagram of type `A` is connected. -/
theorem isConnected_affineDynkinA (n : ℕ) : (affineDynkinA n).IsConnected := by
  refine isConnected_of_rank _ 0 Fin.val fun v hv => ⟨v - 1, ?_, ?_⟩
  · simp [affineDynkinA]
  · rw [Fin.coe_sub_one, if_neg hv]
    exact Nat.sub_one_lt fun h => hv (Fin.ext h)

/-- The extended diagram of type `D` on five vertices is the star with four rays. -/
theorem affineDynkinD_four :
    (affineDynkinD 4).base = 0 ∧ ∀ v w : Fin 5, (affineDynkinD 4).adj v w =
      if v ≠ w ∧ (v.val = 1 ∨ w.val = 1) then 1 else 0 := by
  decide

/-- On seven vertices: the path `0 - ⋯ - 4` with `5` at `3` and `6` at `1`. -/
theorem affineDynkinD_six :
    ∀ v w : Fin 7, (affineDynkinD 6).adj v w =
      if (v.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3),
          (3, 5), (5, 3), (1, 6), (6, 1)]
      then 1 else 0 := by
  decide

/-- The vector with `1` at the four ends and `2` inside has eigenvalue `2` on the extended
diagrams of type `D`. -/
theorem affineDynkinD_eigenvector :
    (∀ v : Fin 6, ∑ w, (affineDynkinD 5).adj v w * ![1, 2, 2, 1, 1, 1] w =
      2 * ![1, 2, 2, 1, 1, 1] v) ∧
    ∀ v : Fin 8, ∑ w, (affineDynkinD 7).adj v w * ![1, 2, 2, 2, 2, 1, 1, 1] w =
      2 * ![1, 2, 2, 2, 2, 1, 1, 1] v := by
  decide

/-- Every extended diagram of type `D` with index at least `4` is connected. -/
theorem isConnected_affineDynkinD {n : ℕ} (hn : 4 ≤ n) : (affineDynkinD n).IsConnected := by
  refine isConnected_of_rank _ 0 Fin.val fun v hv => ?_
  have hv' : 0 < v.val := Nat.pos_of_ne_zero fun h => hv (Fin.ext h)
  have hvn := v.isLt
  refine ⟨⟨if v.val = n then 1 else if v.val + 1 = n then n - 3 else v.val - 1,
    by split_ifs <;> omega⟩, ?_, by dsimp only; split_ifs <;> omega⟩
  simp only [affineDynkinD, ofSimpleGraph_adj, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  split_ifs <;> omega

/-- The extended diagram of `E₆` has the marks `1, 2, 3, 2, 1, 2, 1`, pointed at a mark `1`. -/
theorem affineDynkinE6_eigenvector :
    affineDynkinE6.base = 0 ∧ ∀ v : Fin 7, ∑ w, affineDynkinE6.adj v w * ![1, 2, 3, 2, 1, 2, 1] w =
      2 * ![1, 2, 3, 2, 1, 2, 1] v := by
  decide

/-- The extended diagram of `E₇` has the marks `1, 2, 3, 4, 3, 2, 1, 2`, pointed at a mark `1`. -/
theorem affineDynkinE7_eigenvector :
    affineDynkinE7.base = 0 ∧
      ∀ v : Fin 8, ∑ w, affineDynkinE7.adj v w * ![1, 2, 3, 4, 3, 2, 1, 2] w =
        2 * ![1, 2, 3, 4, 3, 2, 1, 2] v := by
  decide

/-- The extended diagram of `E₈` has the marks `1, 2, 3, 4, 5, 6, 4, 2, 3`, pointed at the mark
`1`. -/
theorem affineDynkinE8_eigenvector :
    affineDynkinE8.base = 0 ∧
      ∀ v : Fin 9, ∑ w, affineDynkinE8.adj v w * ![1, 2, 3, 4, 5, 6, 4, 2, 3] w =
        2 * ![1, 2, 3, 4, 5, 6, 4, 2, 3] v := by
  decide

/-- The three exceptional extended diagrams are connected and are trees: one edge fewer than
vertices. -/
theorem affineDynkinE_trees :
    (affineDynkinE6.IsConnected ∧ ∑ v, ∑ w, affineDynkinE6.adj v w = 12) ∧
      (affineDynkinE7.IsConnected ∧ ∑ v, ∑ w, affineDynkinE7.adj v w = 14) ∧
      (affineDynkinE8.IsConnected ∧ ∑ v, ∑ w, affineDynkinE8.adj v w = 16) :=
  ⟨⟨isConnected_of_rank _ 0 Fin.val (by decide), by decide⟩,
    ⟨isConnected_of_rank _ 0 Fin.val (by decide), by decide⟩,
    ⟨isConnected_of_rank _ 0 Fin.val (by decide), by decide⟩⟩

/-- Taking the base vertex away from the extended diagram of `E₈` leaves `E₈`. -/
theorem affineDynkinE8_restrict :
    ∀ v w : Fin 8, affineDynkinE8.adj v.succ w.succ = (dynkinTypeE 8).adj v w := by
  decide

/-- An extended diagram of type `A` with even index has an odd cycle and is not bipartite; with
odd index it can be bipartite. -/
theorem affineDynkinA_bipartite :
    (¬ ∃ c : Fin 3 → Bool, ∀ v w, (affineDynkinA 2).adj v w ≠ 0 → c v ≠ c w) ∧
      ∃ c : Fin 4 → Bool, ∀ v w, (affineDynkinA 3).adj v w ≠ 0 → c v ≠ c w :=
  ⟨by decide, ![true, false, true, false], by decide⟩

/-- For every `n` the extended diagram of type `A` on `n + 1` vertices is bipartite exactly when
`n` is odd. -/
theorem affineDynkinA_bipartite_iff (n : ℕ) :
    (∃ c : Fin (n + 1) → Bool, ∀ v w, (affineDynkinA n).adj v w ≠ 0 → c v ≠ c w) ↔ Odd n := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hn => ?_⟩
  · have hs : ∀ v : Fin (n + 1), c (v + 1) = !c v := fun v => by
      have h := hc v (v + 1) (by simp [affineDynkinA])
      revert h
      cases c v <;> cases c (v + 1) <;> simp
    have hk : ∀ k (h : k < n + 1), c ⟨k, h⟩ = if Even k then c 0 else !c 0 := by
      intro k
      induction k with
      | zero => intro h; simp
      | succ k ih =>
        intro h
        have e : (⟨k + 1, h⟩ : Fin (n + 1)) = ⟨k, by omega⟩ + 1 := by
          ext
          rw [Fin.val_add_one, if_neg (fun e => by simp [Fin.ext_iff] at e; omega)]
        rw [e, hs, ih]
        rcases Nat.even_or_odd k with h' | h'
        · simp [h', Nat.even_add_one]
        · simp [Nat.not_even_iff_odd.2 h', Nat.even_add_one]
    rcases Nat.even_or_odd n with h' | h'
    · have h := hs (Fin.last n)
      have hn := hk n (by omega)
      rw [if_pos h'] at hn
      rw [Fin.last_add_one, Fin.last, hn] at h
      exact absurd h (by cases c 0 <;> simp)
    · exact h'
  · refine ⟨fun v => decide (Even v.val), fun v w h => ?_⟩
    have key : ∀ v : Fin (n + 1), Even (v + 1).val ↔ ¬ Even v.val := fun v => by
      rw [Fin.val_add_one]
      split_ifs with hv
      · simp [hv, Fin.val_last, Nat.not_even_iff_odd.2 hn]
      · exact Nat.even_add_one
    simp only [ne_eq, decide_eq_decide]
    by_cases h1 : w = v + 1
    · subst h1; rw [key]; tauto
    · have h2 : v = w + 1 := by
        by_contra h2
        exact h (by simp [affineDynkinA, h1, h2])
      subst h2; rw [key]; tauto

/-- The extended diagrams of type `D` on five to nine vertices have one edge fewer than vertices,
so, being connected, they are trees. -/
theorem affineDynkinD_edge_count :
    ∑ v, ∑ w, (affineDynkinD 4).adj v w = 8 ∧ ∑ v, ∑ w, (affineDynkinD 5).adj v w = 10 ∧
      ∑ v, ∑ w, (affineDynkinD 6).adj v w = 12 ∧ ∑ v, ∑ w, (affineDynkinD 8).adj v w = 16 := by
  decide

/-! ### The infinite diagrams -/

/-- The one-sided path: `0` is joined to `1` alone, and a later vertex to its two neighbours. -/
theorem dynkinAInfty_adj (i j : ℕ) :
    dynkinAInfty.adj i j = if j = i + 1 ∨ i = j + 1 then 1 else 0 := by
  simp only [dynkinAInfty, ofSimpleGraph_adj, SimpleGraph.fromRel_adj, ne_eq]
  split_ifs <;> omega

/-- The one-sided path is pointed at its end, the only vertex with a single neighbour. -/
theorem dynkinAInfty_base :
    (∃! w, dynkinAInfty.adj dynkinAInfty.base w ≠ 0) ∧
      ∀ v ≠ dynkinAInfty.base,
        ∃ w w', w ≠ w' ∧ dynkinAInfty.adj v w ≠ 0 ∧ dynkinAInfty.adj v w' ≠ 0 := by
  have h : ∀ i j, dynkinAInfty.adj i j ≠ 0 ↔ j = i + 1 ∨ i = j + 1 := fun i j => by
    rw [dynkinAInfty_adj]; split_ifs <;> simp_all
  simp only [h, show dynkinAInfty.base = 0 from rfl]
  exact ⟨⟨1, Or.inl rfl, fun y hy => by omega⟩,
    fun v hv => ⟨v + 1, v - 1, by omega, Or.inl rfl, Or.inr (by omega)⟩⟩

/-- Pointed at its second vertex the one-sided path is another pointed graph. -/
theorem not_dynkinAInfty_isomorphic_base_one :
    ¬ dynkinAInfty.Isomorphic { dynkinAInfty with base := 1 } := by
  rintro ⟨e, hb, he⟩
  obtain ⟨w, hw, huniq⟩ := dynkinAInfty_base.1
  have key : ∀ x, dynkinAInfty.adj 1 x ≠ 0 → e.symm x = w := fun x hx =>
    huniq _ (by
      have h : dynkinAInfty.adj 1 (e (e.symm x)) =
          dynkinAInfty.adj dynkinAInfty.base (e.symm x) :=
        (congrArg (dynkinAInfty.adj · _) hb).symm.trans (he _ _)
      rw [Equiv.apply_symm_apply] at h
      exact fun h0 => hx (h.trans h0))
  have h02 := (key 0 (by rw [dynkinAInfty_adj]; simp)).trans
    (key 2 (by rw [dynkinAInfty_adj]; simp)).symm
  exact absurd (e.symm.injective h02) (by decide)

/-- The two-sided path looks the same from every vertex. -/
theorem dynkinAInftyInfty_shift (k : ℤ) :
    dynkinAInftyInfty.Isomorphic { dynkinAInftyInfty with base := k } := by
  refine ⟨Equiv.addRight k, by simp [dynkinAInftyInfty, ofSimpleGraph], fun v w => ?_⟩
  simp only [dynkinAInftyInfty, ofSimpleGraph_adj, Equiv.coe_addRight, SimpleGraph.fromRel_adj,
    ne_eq, add_left_inj]
  split_ifs <;> omega

/-- In the two-sided path every vertex has exactly two neighbours, and `0` is joined to `-1`. -/
theorem dynkinAInftyInfty_adj (i j : ℤ) :
    dynkinAInftyInfty.adj i j = if j = i + 1 ∨ j = i - 1 then 1 else 0 := by
  simp only [dynkinAInftyInfty, ofSimpleGraph_adj, SimpleGraph.fromRel_adj, ne_eq]
  split_ifs <;> omega

/-- The infinite diagram of type `D`: `0` and `1` are ends at `2`, and from `2` on it is a path. -/
theorem dynkinDInfty_adj :
    dynkinDInfty.base = 0 ∧ dynkinDInfty.adj 0 1 = 0 ∧ dynkinDInfty.adj 0 2 = 1 ∧
      dynkinDInfty.adj 1 2 = 1 ∧ dynkinDInfty.adj 0 3 = 0 ∧
      ∀ i, 2 ≤ i → dynkinDInfty.adj i (i + 1) = 1 := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, fun i hi => ?_⟩
  rw [dynkinDInfty, ofSimpleGraph_adj, if_pos]
  exact ⟨by omega, Or.inl (Or.inr ⟨by omega, rfl⟩)⟩

/-- `0` is joined to the vertex `2` of the path. -/
theorem dynkinDInfty_adj_zero_two : dynkinDInfty.adj 0 2 = 1 := by
  decide

/-- The path of the infinite diagram of type `D` goes on beyond `2`. -/
theorem dynkinDInfty_adj_two_three : dynkinDInfty.adj 2 3 = 1 := by
  decide

/-- The infinite diagrams are connected. -/
theorem isConnected_infinite :
    dynkinAInfty.IsConnected ∧ dynkinAInftyInfty.IsConnected ∧ dynkinDInfty.IsConnected := by
  refine ⟨isConnected_of_rank _ 0 id fun v hv => ⟨v - 1, ?_, ?_⟩,
    isConnected_of_rank _ 0 Int.natAbs fun v hv => ?_,
    isConnected_of_rank _ 0 (fun v => if v = 2 then 1 else if v = 1 then 2 else v) fun v hv => ?_⟩
  · rw [dynkinAInfty_adj, if_pos (by omega)]
    exact one_ne_zero
  · simp only [id_eq]; omega
  · refine ⟨if 0 < v then v - 1 else v + 1, ?_, by split_ifs <;> omega⟩
    rw [dynkinAInftyInfty_adj, if_pos (by split_ifs <;> omega)]
    exact one_ne_zero
  · rcases (by omega : v = 1 ∨ v = 2 ∨ 3 ≤ v) with rfl | rfl | hv3
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · refine ⟨v - 1, ?_, by split_ifs <;> omega⟩
      rw [dynkinDInfty, ofSimpleGraph_adj, if_pos]
      · exact one_ne_zero
      · exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

theorem dynkinAInfty_quadratic (N : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      (dynkinAInfty.adj i j : ℝ) * g i * g j = ∑ i ∈ Finset.range N, 2 * (g i * g (i + 1)) := by
  induction N with
  | zero => simp [dynkinAInfty_adj]
  | succ N ih =>
    have hrow : ∑ j ∈ Finset.range (N + 1), (dynkinAInfty.adj (N + 1) j : ℝ) * g (N + 1) * g j =
        g (N + 1) * g N := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => ?_]
      · simp [dynkinAInfty_adj]
      · have hj' := Finset.mem_range.1 hj
        rw [dynkinAInfty_adj, if_neg (by omega)]
        simp
    have hcol : ∑ i ∈ Finset.range (N + 1), (dynkinAInfty.adj i (N + 1) : ℝ) * g i * g (N + 1) =
        g N * g (N + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => ?_]
      · simp [dynkinAInfty_adj]
      · have hj' := Finset.mem_range.1 hj
        rw [dynkinAInfty_adj, if_neg (by omega)]
        simp
    have hdiag : dynkinAInfty.adj (N + 1) (N + 1) = 0 := by
      rw [dynkinAInfty_adj, if_neg (by omega)]
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ (n := N + 1), Finset.sum_add_distrib]
    rw [ih, hrow, hcol, hdiag, Finset.sum_range_succ _ N]
    push_cast
    ring

/-- The one-sided path has norm two: on finitely many vertices its quadratic form is at most
twice the sum of squares, two is the least such bound, and `i + 1` is an eigenvector for two. -/
theorem dynkinAInfty_norm_two :
    (∀ (N : ℕ) (g : ℕ → ℝ), ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        (dynkinAInfty.adj i j : ℝ) * g i * g j ≤ 2 * ∑ i ∈ Finset.range (N + 1), g i ^ 2) ∧
      (∀ t : ℝ, t < 2 → ∃ (N : ℕ) (g : ℕ → ℝ), t * ∑ i ∈ Finset.range (N + 1), g i ^ 2 <
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (dynkinAInfty.adj i j : ℝ) * g i * g j) ∧
      ∀ i, ∑ j ∈ Finset.range (i + 2), dynkinAInfty.adj i j * (j + 1) = 2 * (i + 1) := by
  refine ⟨fun N g => ?_, fun t ht => ?_, fun i => ?_⟩
  · rw [dynkinAInfty_quadratic]
    calc ∑ i ∈ Finset.range N, 2 * (g i * g (i + 1))
        ≤ ∑ i ∈ Finset.range N, (g i ^ 2 + g (i + 1) ^ 2) :=
          Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (g i - g (i + 1))]
      _ ≤ 2 * ∑ i ∈ Finset.range (N + 1), g i ^ 2 := by
          rw [Finset.sum_add_distrib, two_mul]
          refine add_le_add ?_ ?_
          · rw [Finset.sum_range_succ]
            nlinarith [sq_nonneg (g N)]
          · rw [Finset.sum_range_succ' (fun i => g i ^ 2)]
            nlinarith [sq_nonneg (g 0)]
  · obtain ⟨N, hN⟩ := exists_nat_gt (t / (2 - t))
    refine ⟨N, fun _ => 1, ?_⟩
    rw [dynkinAInfty_quadratic]
    have h2 : (0 : ℝ) < 2 - t := by linarith
    have h := (div_lt_iff₀ h2).1 hN
    simp
    nlinarith
  · rcases i with _ | i
    · simp [dynkinAInfty_adj]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_eq_zero fun j hj => ?_]
      · simp [dynkinAInfty_adj]
        ring
      · have hj' := Finset.mem_range.1 hj
        rw [dynkinAInfty_adj, if_neg (by omega)]
        simp

/-- On `D₅` a positive eigenvector equal to `1` at the base has at the two short ends a value
which is no algebraic integer. -/
theorem dynkinTypeD_five_ends_not_isIntegral (δ : ℝ) (f : Fin 5 → ℝ) (hpos : ∀ v, 0 < f v)
    (h0 : f 0 = 1) (hf : ∀ v, ∑ w, ((dynkinTypeD 5).adj v w : ℝ) * f w = δ * f v) :
    f 3 = f 4 ∧ ¬ IsIntegral ℤ (f 3) := by
  have a : ∀ v w : Fin 5, (dynkinTypeD 5).adj v w =
      if (v.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (2, 4), (4, 2)]
      then 1 else 0 := by decide
  have e0 := hf 0
  have e1 := hf 1
  have e2 := hf 2
  have e3 := hf 3
  have e4 := hf 4
  simp [Fin.sum_univ_five, a, h0] at e0 e1 e2 e3 e4
  have hδ : 0 < δ := e0 ▸ hpos 1
  have h34 : f 3 = f 4 := mul_left_cancel₀ hδ.ne' (e3.symm.trans e4)
  refine ⟨h34, fun hi => ?_⟩
  have hu : (δ ^ 2) ^ 2 - 4 * δ ^ 2 + 2 = 0 := by
    have h1 : f 1 = δ := e0
    have h2 : f 2 = δ ^ 2 - 1 := by nlinarith
    rw [h1, ← h34] at e2
    have : δ * (δ * f 2 - δ) = 2 * f 2 := by nlinarith
    rw [h2] at this
    nlinarith
  have hx : 2 * f 3 ^ 2 = δ ^ 2 := by
    have h2 : f 2 = δ ^ 2 - 1 := by nlinarith
    have h3 : δ * f 3 = δ ^ 2 - 1 := by rw [← h2, e3]
    have : δ ^ 2 * (2 * f 3 ^ 2) = δ ^ 2 * δ ^ 2 := by nlinarith
    exact mul_left_cancel₀ (by positivity) this
  have half : IsIntegral ℤ (1 / 2 : ℝ) := by
    have h : (1 / 2 : ℝ) = f 3 ^ 2 + f 3 ^ 2 - f 3 ^ 4 := by
      rw [← hx] at hu
      nlinarith
    rw [h]
    exact ((hi.pow 2).add (hi.pow 2)).sub (hi.pow 4)
  rw [show (1 / 2 : ℝ) = algebraMap ℚ ℝ (1 / 2) by simp,
    isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective] at half
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 half
  have : (2 * n : ℤ) = 1 := by exact_mod_cast (by simp at hn ⊢; linarith : ((2 * n : ℤ) : ℚ) = 1)
  omega

/-! ### Mathlib's paths and cycles -/

/-- `Aₙ` is Mathlib's path graph on its vertices. -/
theorem dynkinTypeA_adj_pathGraph (n : ℕ) (v w : Fin (n - 1 + 1)) :
    (dynkinTypeA n).adj v w = 1 ↔ (SimpleGraph.pathGraph (n - 1 + 1)).Adj v w := by
  rw [dynkinTypeA_adj_eq_one_iff, SimpleGraph.pathGraph_adj]
  omega

/-- For `n ≥ 2` the extended diagram of type `A` is Mathlib's cycle graph on `n + 1` vertices. -/
theorem affineDynkinA_eq_cycleGraph (n : ℕ) (v w : Fin (n + 2 + 1)) :
    (affineDynkinA (n + 2)).adj v w =
      if (SimpleGraph.cycleGraph (n + 2 + 1)).Adj v w then 1 else 0 := by
  have hne : ∀ a : Fin (n + 2 + 1), a + 1 + 1 ≠ a := fun a h => by
    have h2 : (1 : Fin (n + 2 + 1)) + 1 = 0 := add_eq_left.1 ((add_assoc a 1 1).symm.trans h)
    simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt] at h2
  simp only [affineDynkinA, SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, add_comm (1 : Fin _)]
  by_cases hw : w = v + 1
  · subst hw
    simp [(hne v).symm]
  · by_cases hv : v = w + 1
    · subst hv
      simp [(hne w).symm]
    · simp [hw, hv]

/-- The one-sided path is the Hasse diagram of `ℕ`, the two-sided one that of `ℤ`. -/
theorem infinitePaths_adj_hasse :
    (∀ i j : ℕ, dynkinAInfty.adj i j = 1 ↔ (SimpleGraph.hasse ℕ).Adj i j) ∧
      ∀ i j : ℤ, dynkinAInftyInfty.adj i j = 1 ↔ (SimpleGraph.hasse ℤ).Adj i j := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [dynkinAInfty_adj, SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq,
      Nat.covBy_iff_add_one_eq]
    split_ifs with h <;> simp <;> omega
  · rw [dynkinAInftyInfty_adj, SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq,
      Order.covBy_iff_add_one_eq]
    split_ifs with h <;> simp <;> omega

/-- All edges of the infinite diagram of type `D`. -/
theorem dynkinDInfty_adj_eq (i j : ℕ) :
    dynkinDInfty.adj i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (0 < i ∧ j = i + 1) ∨ (0 < j ∧ i = j + 1)
      then 1 else 0 := by
  rw [dynkinDInfty, ofSimpleGraph_adj]
  refine if_congr ?_ rfl rfl
  simp only [SimpleGraph.fromRel_adj, ne_eq]
  omega

/-! ### Subfactors -/

/-- A factor of type II₁ in itself has principal graph `A₂`. -/
theorem isPrincipalGraph_self_dynkinTypeA {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    M.IsPrincipalGraph M (dynkinTypeA 2) :=
  (VonNeumannAlgebra.FactorPrincipalGraphSanity.isPrincipalGraph_self_iff hM _).2
    ⟨Equiv.refl _, rfl, by decide⟩

/-- A hyperfinite subfactor of index two has principal graph `A₃`, pointed at an end. -/
theorem exists_isPrincipalGraph_dynkinTypeA_three :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), M.IsHyperfiniteB ∧ VonNeumannAlgebra.jonesIndex N M = 2 ∧
        N.IsPrincipalGraph M (dynkinTypeA 3) := by
  obtain ⟨H, i1, i2, i3, N, M, hyp, hidx, h⟩ :=
    VonNeumannAlgebra.FactorPrincipalGraphSanity.exists_isHyperfinite_isPrincipalGraph_line
  exact ⟨H, i1, i2, i3, N, M, hyp, hidx,
    VonNeumannAlgebra.FactorPrincipalGraphSanity.isPrincipalGraph_of_isomorphic
      (Γ' := dynkinTypeA 3) h ⟨Equiv.refl _, rfl, by decide⟩⟩

/-- A subfactor of index three has principal graph `A₅`. -/
theorem exists_isPrincipalGraph_dynkinTypeA_five :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), VonNeumannAlgebra.jonesIndex N M = 3 ∧
        N.IsPrincipalGraph M (dynkinTypeA 5) := by
  obtain ⟨H, i1, i2, i3, N, M, hidx, h, -⟩ :=
    VonNeumannAlgebra.FactorPrincipalGraphSanity.exists_isPrincipalGraph_line_five
  exact ⟨H, i1, i2, i3, N, M, hidx,
    VonNeumannAlgebra.FactorPrincipalGraphSanity.isPrincipalGraph_of_isomorphic
      (Γ' := dynkinTypeA 5) h ⟨Equiv.refl _, rfl, by decide⟩⟩

end PointedGraph
