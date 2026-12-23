import Canon.Published3.Graph.SpokeGraph
import Canon.Lemmas.Links3.Graph.SpokeGraph
import Canon.Lemmas.Links3.Graph.ThreeArmTree
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for spoke graphs

* a graph is a spoke graph exactly if it is isomorphic to the graph of some arms;
* the `4`-spokes `S(a, b, c, d)` of the source: four arms, each with an edge;
* the valences of the centre and of the other vertices, and the number of vertices;
* the exceptional extended Dynkin diagrams are `S(2, 2, 2)`, `S(3, 3, 1)` and `S(5, 2, 1)`;
* paths are spoke graphs, cycles and trees with two branch vertices are none.
-/

namespace Published3.SpokeGraphSanity

universe u

open PointedGraph

variable {V : Type u} {G : SimpleGraph V} {c : V}

/-- A graph is a spoke graph with centre `c` exactly if it is isomorphic to the graph of some arms,
with `c` going to the centre. -/
theorem isSpokeGraph_iff_exists_iso :
    IsSpokeGraph G c ↔ ∃ (ι : Type u) (a : ι → ℕ∞) (e : G ≃g spokeGraph a), e c = none :=
  SpokeGraph.isSpokeGraph_iff

/-- **The `4`-spokes**: a spoke graph whose centre has valence four is `S(a, b, c, d)` for four
lengths, none of them zero, and conversely. -/
theorem isSpokeGraph_four_iff :
    (IsSpokeGraph G c ∧ (G.neighborSet c).encard = 4) ↔
      ∃ (a : Fin 4 → ℕ∞) (e : G ≃g spokeGraph a), (∀ i, a i ≠ 0) ∧ e c = none := by
  constructor
  · rintro ⟨h, h4⟩
    obtain ⟨a, e, he, hi⟩ := SpokeGraph.exists_iso_spokeGraph h
    have hfin : (G.neighborSet c).Finite := Set.finite_of_encard_eq_coe (k := 4) h4
    have := hfin.fintype
    have hcard : Fintype.card (G.neighborSet c) = 4 := by
      have h5 := (G.neighborSet c).encard_eq_coe_toFinset_card
      rw [h4, Set.toFinset_card] at h5
      exact_mod_cast h5.symm
    let f : Fin 4 ≃ G.neighborSet c := (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨g, hg⟩ := SpokeGraph.exists_iso_reindex f a
    refine ⟨fun i => a (f i), e.trans g.symm, fun i => ?_, ?_⟩
    · obtain ⟨h0, -⟩ := hi (f i)
      exact pos_iff_ne_zero.1 (by exact_mod_cast h0)
    · change g.symm (e c) = none
      rw [he, ← hg, g.symm_apply_apply]
  · rintro ⟨a, e, ha, he⟩
    have hG : IsSpokeGraph G c := by
      obtain ⟨g, hg⟩ := SpokeGraph.exists_iso_reindex (Equiv.ulift.{u} : ULift (Fin 4) ≃ Fin 4) a
      refine SpokeGraph.isSpokeGraph_iff.2 ⟨_, _, e.trans g.symm, ?_⟩
      change g.symm (e c) = none
      rw [he, ← hg, g.symm_apply_apply]
    refine ⟨hG, ?_⟩
    have h3 : (spokeGraph a).neighborSet (e c) = e '' G.neighborSet c := by
      ext w
      obtain ⟨w, rfl⟩ := e.surjective w
      simp [e.map_adj_iff]
    have h4 := SpokeGraph.encard_neighborSet_none a
    rw [← he, h3, e.injective.encard_image] at h4
    rw [h4, show {i | a i ≠ 0} = Set.univ from Set.eq_univ_of_forall ha]
    simp

/-- The graph `S(a₁, …, aₘ)` has `a₁ + ⋯ + aₘ + 1` vertices. -/
theorem card_vertices {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    Nat.card (SpokeVertex fun i => (a i : ℕ∞)) = ∑ i, a i + 1 := by
  have e : SpokeVertex (fun i => (a i : ℕ∞)) ≃ Option (Σ i, Fin (a i)) :=
    Equiv.optionCongr (Equiv.sigmaCongrRight fun i =>
      (Equiv.subtypeEquivRight fun k => Nat.cast_lt).trans Fin.equivSubtype.symm)
  rw [Nat.card_congr e]
  simp

/-- The library's trees with three arms, from which it builds the Dynkin diagrams of type `D` and
`E`, are the graphs `S(p, q, r)`. So the extended diagrams of `E₆`, `E₇` and `E₈` are `S(2, 2, 2)`,
`S(3, 3, 1)` and `S(5, 2, 1)`. -/
theorem threeArmTree_eq (p q r : ℕ) :
    ∃ e : SpokeVertex ![(p : ℕ∞), q, r] ≃ Fin (p + q + r + 1),
      (e none).val = p ∧ ∀ v w, (threeArmTree p q r).adj (e v) (e w) = 1 ↔
        (spokeGraph ![(p : ℕ∞), q, r]).Adj v w :=
  SpokeGraph.exists_equiv_threeArmTree p q r

/-- In `S(2, 1)` the vertices are the centre, two vertices on the first arm and one on the second;
exactly the three edges of the two arms occur. -/
theorem spokeGraph_two_one (x y z : SpokeVertex ![(2 : ℕ∞), 1])
    (hx : x = some ⟨0, 0, by decide⟩) (hy : y = some ⟨0, 1, by decide⟩)
    (hz : z = some ⟨1, 0, by decide⟩) :
    (spokeGraph ![(2 : ℕ∞), 1]).Adj none x ∧ (spokeGraph ![(2 : ℕ∞), 1]).Adj x y ∧
      (spokeGraph ![(2 : ℕ∞), 1]).Adj none z ∧ ¬ (spokeGraph ![(2 : ℕ∞), 1]).Adj none y ∧
      ¬ (spokeGraph ![(2 : ℕ∞), 1]).Adj x z ∧ ¬ (spokeGraph ![(2 : ℕ∞), 1]).Adj y z := by
  subst hx hy hz
  simp [SpokeGraph.spokeGraph_adj]

/-- A path is a spoke graph about each of its vertices. -/
theorem isSpokeGraph_pathGraph (n : ℕ) (v : Fin (n + 1)) :
    IsSpokeGraph (SimpleGraph.pathGraph (n + 1)) v := by
  refine ⟨SpokeGraph.isTree_of_rank 0 Fin.val ?_ ?_ ?_, fun w _ => ?_⟩
  · intro v w h
    rw [SimpleGraph.pathGraph_adj] at h
    omega
  · intro v hv
    have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
    refine ⟨⟨v.val - 1, by omega⟩, ?_, by change v.val - 1 < v.val; omega⟩
    rw [SimpleGraph.pathGraph_adj]
    right
    change v.val - 1 + 1 = v.val
    omega
  · intro v w w' h h' hlt hlt'
    rw [SimpleGraph.pathGraph_adj] at h h'
    exact Fin.ext (by omega)
  · have h : Fin.val '' (SimpleGraph.pathGraph (n + 1)).neighborSet w ⊆
        {w.val - 1, w.val + 1} := by
      rintro _ ⟨x, hx, rfl⟩
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [← Fin.val_injective.encard_image]
    refine (Set.encard_le_encard h).trans ((Set.encard_insert_le _ _).trans ?_)
    rw [Set.encard_singleton, one_add_one_eq_two]

/-- A cycle is no spoke graph. -/
theorem not_isSpokeGraph_cycleGraph (n : ℕ) (v : Fin (n + 3)) :
    ¬ IsSpokeGraph (SimpleGraph.cycleGraph (n + 3)) v := fun h =>
  SimpleGraph.isAcyclic_iff_free_cycleGraph.1 h.1.isAcyclic (n + 3) (by omega)
    (SimpleGraph.IsContained.refl _)

/-- A tree with two branch vertices, here the extended diagram of type `D` on six vertices, is no
spoke graph, whatever the centre. -/
theorem not_isSpokeGraph_two_branches (c : Fin 6) :
    ¬ IsSpokeGraph (SimpleGraph.fromRel fun v w => (affineDynkinD 5).adj v w ≠ 0) c := by
  rintro ⟨-, h⟩
  have key : ∀ (G : SimpleGraph (Fin 6)) (v x y z : Fin 6), x ≠ y → x ≠ z → y ≠ z → G.Adj v x →
      G.Adj v y → G.Adj v z → ¬ (G.neighborSet v).encard ≤ 2 := by
    intro G v x y z hxy hxz hyz hx hy hz h2
    have hsub : ({x, y, z} : Set (Fin 6)) ⊆ G.neighborSet v := by
      rintro w (rfl | rfl | rfl) <;> assumption
    have h3 := (Set.encard_le_encard hsub).trans h2
    rw [Set.encard_insert_of_notMem (by simp [hxy, hxz]), Set.encard_pair hyz] at h3
    exact absurd h3 (by decide)
  by_cases hc : c = 1
  · refine key _ 2 1 3 4 (by decide) (by decide) (by decide) ?_ ?_ ?_ (h 2 (by rw [hc]; decide)) <;>
      decide
  · refine key _ 1 0 2 5 (by decide) (by decide) (by decide) ?_ ?_ ?_ (h 1 (Ne.symm hc)) <;> decide

end Published3.SpokeGraphSanity
