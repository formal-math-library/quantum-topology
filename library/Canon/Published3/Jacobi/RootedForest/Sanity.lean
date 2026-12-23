/-
Tests for the rooted forests among the Jacobi diagrams.
-/
import Canon.Published3.Jacobi.RootedForest
import Canon.Lemmas.Jacobi.Forest.AttachStar
import Canon.Lemmas.Jacobi.TreeValues
import Canon.Lemmas.Jacobi.Wheeling.GlueStack

/-!
# Tests for rooted forests

A chord is a rooted tree exactly when one of its two ends, and not both, lies at the site of the
roots, and a tripod exactly when one of its three ends, and no other, does.  The diagram without
legs is a rooted forest, and the disjoint union of two diagrams is one exactly when both are.  A
connected diagram is a rooted forest exactly when it is a tree with one leg at the site of the
roots.  A diagram with a cycle is never a rooted forest, whatever its legs are.  A rooted forest
has as many trees as legs at the site of the roots.
-/

namespace Published3

namespace RootedForestTest

open Jacobi Jacobi.Diagram Jacobi.SmallDiagram Jacobi.TangleDiagram

variable {S : Type}

/-- A connected diagram is a rooted forest exactly when it is a tree with exactly one leg at the
site of the roots. -/
theorem isRootedForest_iff_of_connected (z : S) (D : TangleDiagram S) (hD : D.graph.Connected) :
    IsRootedForest z D ↔ D.IsTree ∧ (D.legs z).length = 1 := by
  obtain ⟨⟨a₀⟩, hl⟩ := hD
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨⟨⟨⟨a₀⟩, hl⟩, hc⟩, ?_⟩
    obtain ⟨l, ⟨hlz, -⟩, hu⟩ := h a₀
    rw [List.length_eq_one_iff]
    refine ⟨l, ?_⟩
    have hall : ∀ m ∈ D.legs z, m = l := fun m hm => hu m ⟨hm, hl _ _⟩
    have hn := D.legs_nodup z
    rcases hL : D.legs z with _ | ⟨b, _ | ⟨c, t⟩⟩
    · rw [hL] at hlz
      exact absurd hlz List.not_mem_nil
    · rw [hall b (hL ▸ List.mem_singleton_self b)]
    · rw [hL] at hn hall
      have h1 := hall b (by simp)
      have h2 := hall c (by simp)
      simp [h1, h2] at hn
  · rintro ⟨⟨-, hc⟩, h⟩
    obtain ⟨l, hL⟩ := List.length_eq_one_iff.mp h
    refine ⟨hc, fun a => ⟨l, ⟨hL ▸ List.mem_singleton_self l, hl _ _⟩, ?_⟩⟩
    rintro m ⟨hm, -⟩
    rw [hL] at hm
    exact List.mem_singleton.mp hm

/-- A chord between two sites is a rooted forest, a single tree without trivalent vertices,
exactly when one of its ends, and not both, lies at the site of the roots. -/
theorem isRootedForest_strandChord_iff [DecidableEq S] (z a b : S) :
    IsRootedForest z (strandChord a b) ↔ (z = a ∧ z ≠ b) ∨ (z ≠ a ∧ z = b) := by
  have e : ((strandChord a b).legs z).length
      = (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
    change ((if z = a then [(0 : Fin 2)] else []) ++ (if z = b then [1] else [])).length = _
    rw [List.length_append]
    split_ifs <;> rfl
  rw [isRootedForest_iff_of_connected z _ (strandChord_isTree a b).1, e,
    and_iff_right (strandChord_isTree a b)]
  split_ifs <;> simp_all

/-- A tripod with its ends at three sites is a rooted forest exactly when one of its ends, and no
other, lies at the site of the roots. -/
theorem isRootedForest_strandTripod_iff [DecidableEq S] (z a b c : S) :
    IsRootedForest z (strandTripod a b c) ↔
      (z = a ∧ z ≠ b ∧ z ≠ c) ∨ (z ≠ a ∧ z = b ∧ z ≠ c) ∨ (z ≠ a ∧ z ≠ b ∧ z = c) := by
  have e : ((strandTripod a b c).legs z).length
      = (if z = a then 1 else 0) + ((if z = b then 1 else 0) + (if z = c then 1 else 0)) := by
    change ((if z = a then [(0 : Fin 3)] else []) ++ ((if z = b then [1] else []) ++
      (if z = c then [2] else []))).length = _
    rw [List.length_append, List.length_append]
    split_ifs <;> rfl
  rw [isRootedForest_iff_of_connected z _ (strandTripod_isTree a b c).1, e,
    and_iff_right (strandTripod_isTree a b c)]
  split_ifs <;> simp_all

/-- A diagram without vertices is a rooted forest, one without trees. -/
theorem isRootedForest_of_isEmpty (z : S) (D : TangleDiagram S) [IsEmpty D.V] [IsEmpty D.L] :
    IsRootedForest z D :=
  ⟨not_hasCycle_of_isEmpty D.graph, fun a => isEmptyElim a⟩

/-- A diagram with a cycle is not a rooted forest, although exactly one of its legs may lie at the
site of the roots: here two trivalent vertices are joined by two edges, and one of the two legs
lies at the site `z`. -/
theorem not_isRootedForest_doubleEdge [DecidableEq S] (z b : S) :
    ¬ IsRootedForest z (doubleEdge z b) := by
  rintro ⟨h, -⟩
  refine h ⟨Sum.inl ((0 : Fin 2), 0), Relation.TransGen.head (b := Sum.inl ((1 : Fin 2), 1))
    ⟨rfl, ?_⟩ (Relation.TransGen.single ⟨rfl, ?_⟩)⟩
  · change (Sum.inl (1, 1) : HalfEdge (Fin 2) (Fin 2)) ≠ doubleEdgeGraph.pair (Sum.inl (0, 0))
    decide
  · change (Sum.inl (0, 0) : HalfEdge (Fin 2) (Fin 2)) ≠ doubleEdgeGraph.pair (Sum.inl (1, 1))
    decide

/-- In a disjoint union the legs at a site that can be reached from a vertex of the first diagram
are those of the first diagram. -/
private theorem existsUnique_stack_inl_iff (z : S) (D E : TangleDiagram S) (a : D.V ⊕ D.L) :
    (∃! l : (D.stack E).L, l ∈ (D.stack E).legs z ∧
        (D.stack E).graph.Linked (Sum.map Sum.inl Sum.inl a) (Sum.inr l)) ↔
      ∃! l : D.L, l ∈ D.legs z ∧ D.graph.Linked a (Sum.inr l) := by
  have key : ∀ l : D.L ⊕ E.L, (l ∈ (D.stack E).legs z ∧
      (D.stack E).graph.Linked (Sum.map Sum.inl Sum.inl a) (Sum.inr l)) ↔
        ∃ m : D.L, l = Sum.inl m ∧ m ∈ D.legs z ∧ D.graph.Linked a (Sum.inr m) := by
    intro l
    constructor
    · rintro ⟨hm, hl⟩
      obtain ⟨b, hb, hab⟩ := Linked.of_sum_inl hl
      rcases b with v | m
      · exact absurd hb Sum.inr_ne_inl
      · obtain rfl : l = Sum.inl m := Sum.inr_injective hb
        refine ⟨m, rfl, ?_, hab⟩
        rcases List.mem_append.mp hm with h | h
        · exact (List.mem_map_of_injective Sum.inl_injective).mp h
        · obtain ⟨_, -, h⟩ := List.mem_map.mp h
          exact absurd h Sum.inr_ne_inl
    · rintro ⟨m, rfl, hm, hl⟩
      exact ⟨List.mem_append_left _ (List.mem_map_of_mem hm), Linked.sum_inl E.graph hl⟩
  constructor
  · rintro ⟨l, hl, hu⟩
    obtain ⟨m, rfl, hm⟩ := (key l).mp hl
    exact ⟨m, hm, fun n hn => Sum.inl_injective (hu _ ((key _).mpr ⟨n, rfl, hn⟩))⟩
  · rintro ⟨m, hm, hu⟩
    refine ⟨Sum.inl m, (key _).mpr ⟨m, rfl, hm⟩, fun l hl => ?_⟩
    obtain ⟨n, rfl, hn⟩ := (key l).mp hl
    rw [hu n hn]

/-- In a disjoint union the legs at a site that can be reached from a vertex of the second diagram
are those of the second diagram. -/
private theorem existsUnique_stack_inr_iff (z : S) (D E : TangleDiagram S) (a : E.V ⊕ E.L) :
    (∃! l : (D.stack E).L, l ∈ (D.stack E).legs z ∧
        (D.stack E).graph.Linked (Sum.map Sum.inr Sum.inr a) (Sum.inr l)) ↔
      ∃! l : E.L, l ∈ E.legs z ∧ E.graph.Linked a (Sum.inr l) := by
  have key : ∀ l : D.L ⊕ E.L, (l ∈ (D.stack E).legs z ∧
      (D.stack E).graph.Linked (Sum.map Sum.inr Sum.inr a) (Sum.inr l)) ↔
        ∃ m : E.L, l = Sum.inr m ∧ m ∈ E.legs z ∧ E.graph.Linked a (Sum.inr m) := by
    intro l
    constructor
    · rintro ⟨hm, hl⟩
      obtain ⟨b, hb, hab⟩ := Linked.of_sum_inr hl
      rcases b with v | m
      · exact absurd hb Sum.inr_ne_inl
      · obtain rfl : l = Sum.inr m := Sum.inr_injective hb
        refine ⟨m, rfl, ?_, hab⟩
        rcases List.mem_append.mp hm with h | h
        · obtain ⟨_, -, h⟩ := List.mem_map.mp h
          exact absurd h Sum.inl_ne_inr
        · exact (List.mem_map_of_injective Sum.inr_injective).mp h
    · rintro ⟨m, rfl, hm, hl⟩
      exact ⟨List.mem_append_right _ (List.mem_map_of_mem hm), Linked.sum_inr D.graph hl⟩
  constructor
  · rintro ⟨l, hl, hu⟩
    obtain ⟨m, rfl, hm⟩ := (key l).mp hl
    exact ⟨m, hm, fun n hn => Sum.inr_injective (hu _ ((key _).mpr ⟨n, rfl, hn⟩))⟩
  · rintro ⟨m, hm, hu⟩
    refine ⟨Sum.inr m, (key _).mpr ⟨m, rfl, hm⟩, fun l hl => ?_⟩
    obtain ⟨n, rfl, hn⟩ := (key l).mp hl
    rw [hu n hn]

/-- The disjoint union of two diagrams is a rooted forest exactly when both of them are. -/
theorem isRootedForest_stack_iff (z : S) (D E : TangleDiagram S) :
    IsRootedForest z (D.stack E) ↔ IsRootedForest z D ∧ IsRootedForest z E := by
  have hc : (D.stack E).graph.HasCycle ↔ D.graph.HasCycle ∨ E.graph.HasCycle :=
    hasCycle_sum_iff D.graph E.graph
  constructor
  · rintro ⟨h, hl⟩
    rw [hc, not_or] at h
    exact ⟨⟨h.1, fun a => (existsUnique_stack_inl_iff z D E a).mp (hl _)⟩,
      ⟨h.2, fun a => (existsUnique_stack_inr_iff z D E a).mp (hl _)⟩⟩
  · rintro ⟨⟨h1, hl1⟩, h2, hl2⟩
    refine ⟨fun h => (hc.mp h).elim h1 h2, ?_⟩
    rintro ((v | v) | (l | l))
    · exact (existsUnique_stack_inl_iff z D E (Sum.inl v)).mpr (hl1 _)
    · exact (existsUnique_stack_inr_iff z D E (Sum.inl v)).mpr (hl2 _)
    · exact (existsUnique_stack_inl_iff z D E (Sum.inr l)).mpr (hl1 _)
    · exact (existsUnique_stack_inr_iff z D E (Sum.inr l)).mpr (hl2 _)

/-- The trees of a rooted forest correspond to the legs at the site of the roots: two such legs in
one component are equal, and every component has one. -/
theorem components_equiv_roots (z : S) (D : TangleDiagram S) (h : IsRootedForest z D) :
    Function.Bijective (fun l : {l : D.L // l ∈ D.legs z} =>
      Quot.mk D.graph.Linked (Sum.inr l.1)) := by
  have he : Equivalence D.graph.Linked :=
    ⟨Linked.refl _, Linked.symm, Linked.trans⟩
  constructor
  · rintro ⟨l, hl⟩ ⟨m, hm⟩ hlm
    have h1 : D.graph.Linked (Sum.inr l) (Sum.inr m) :=
      he.eqvGen_iff.mp (Quot.eqvGen_exact hlm)
    exact Subtype.ext ((h.2 (Sum.inr l)).unique ⟨hl, Linked.refl _ _⟩ ⟨hm, h1⟩)
  · rintro ⟨a⟩
    obtain ⟨l, ⟨hl, hal⟩, -⟩ := h.2 a
    exact ⟨⟨l, hl⟩, Quot.sound hal.symm⟩

end RootedForestTest

end Published3
