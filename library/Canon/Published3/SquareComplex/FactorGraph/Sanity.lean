/-
Tests for the factor trees of a square complex.
-/
import Canon.Published3.SquareComplex.FactorGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.SuccPred

/-!
# Tests for the factor trees of a square complex

For the product of a tree and a connected graph the construction gives the tree back, as for the
plane, the universal cover of the torus. The distance in the new graph is the number of edges that
are not collapsed on a shortest path. A hexagon, which bounds no squares, gives a triangle.
-/

namespace Published3.SquareComplex.FactorGraphSanity

open SimpleGraph

variable {X α β : Type*}

/-- Property. If the complex is the product of two graphs `G` and `H`, with `H` connected, then `G`
is left when the edges of `H` are collapsed. -/
theorem nonempty_factorGraph_boxProd_iso (G : SimpleGraph α) {H : SimpleGraph β}
    (hH : H.Connected) :
    Nonempty (factorGraph (G □ (⊥ : SimpleGraph β)) ((⊥ : SimpleGraph α) □ H) ≃g G) := by
  obtain ⟨b₀⟩ := hH.nonempty
  have hfst {x y : α × β} (h : ((⊥ : SimpleGraph α) □ H).Reachable x y) : x.1 = y.1 := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h _ ih =>
      rw [boxProd_adj] at h
      exact (h.resolve_left fun h => h.1).2.trans ih
  have hmk (a : α) (b c : β) : ((⊥ : SimpleGraph α) □ H).Reachable (a, b) (a, c) := by
    obtain ⟨p⟩ := hH.preconnected b c
    exact ⟨p.boxProdRight ⊥ a⟩
  let e : ((⊥ : SimpleGraph α) □ H).ConnectedComponent ≃ α :=
    { toFun := ConnectedComponent.lift Prod.fst fun _ _ p _ => hfst ⟨p⟩
      invFun := fun a => connectedComponentMk _ (a, b₀)
      left_inv := fun c => by
        induction c using ConnectedComponent.ind with
        | h x => exact ConnectedComponent.sound (hmk x.1 b₀ x.2)
      right_inv := fun a => rfl }
  refine ⟨⟨e, fun {c d} => ?_⟩⟩
  induction c using ConnectedComponent.ind with | h x => ?_
  induction d using ConnectedComponent.ind with | h y => ?_
  change G.Adj x.1 y.1 ↔ _
  rw [factorGraph, map_adj']
  constructor
  · intro h
    refine ⟨fun hxy => h.ne (hfst (ConnectedComponent.exact hxy)), (x.1, b₀), (y.1, b₀), ?_,
      ConnectedComponent.sound (hmk _ _ _), ConnectedComponent.sound (hmk _ _ _)⟩
    exact boxProd_adj.2 (Or.inl ⟨h, rfl⟩)
  · rintro ⟨-, u, v, huv, hu, hv⟩
    rw [← hfst (ConnectedComponent.exact hu), ← hfst (ConnectedComponent.exact hv)]
    exact ((boxProd_adj.1 huv).resolve_right fun h => h.1).1

/-- Property. If `G` is a tree, then so is what is left of the product. -/
theorem isTree_factorGraph_boxProd {G : SimpleGraph α} {H : SimpleGraph β} (hG : G.IsTree)
    (hH : H.Connected) :
    (factorGraph (G □ (⊥ : SimpleGraph β)) ((⊥ : SimpleGraph α) □ H)).IsTree := by
  obtain ⟨e⟩ := nonempty_factorGraph_boxProd_iso G hH
  exact e.isTree_iff.2 hG

/-- Example. The plane squared by the integer points is the universal cover of the torus with one
square. When the vertical edges are collapsed, the line remains, and this is a tree. -/
theorem nonempty_factorGraph_plane_iso :
    Nonempty (factorGraph (hasse ℤ □ (⊥ : SimpleGraph ℤ)) ((⊥ : SimpleGraph ℤ) □ hasse ℤ) ≃g
      hasse ℤ) :=
  nonempty_factorGraph_boxProd_iso _ ⟨hasse_preconnected_of_succ ℤ⟩

open Classical in
/-- Property. Two vertices are joined by a path with at most `k` edges outside `B` exactly when
their images are joined by a path with at most `k` edges. So the distance of the images is the
smallest number of edges that are not collapsed. -/
theorem exists_walk_iff (W B : SimpleGraph X) (x y : X) (k : ℕ) :
    (∃ p : (W ⊔ B).Walk x y, p.darts.countP (fun d => ¬ B.Adj d.fst d.snd) ≤ k) ↔
      ∃ q : (factorGraph W B).Walk (B.connectedComponentMk x) (B.connectedComponentMk y),
        q.length ≤ k := by
  have hB {x z : X} (h : B.Reachable x z) (p : (W ⊔ B).Walk z y) : ∃ p' : (W ⊔ B).Walk x y,
      p'.darts.countP (fun d => ¬ B.Adj d.fst d.snd) =
        p.darts.countP (fun d => ¬ B.Adj d.fst d.snd) := by
    obtain ⟨r⟩ := h
    induction r with
    | nil => exact ⟨p, rfl⟩
    | cons h _ ih =>
      obtain ⟨p', hp'⟩ := ih p
      exact ⟨.cons (Or.inr h) p', by
        rw [Walk.darts_cons, List.countP_cons_of_neg (by simpa using h), hp']⟩
  constructor
  · rintro ⟨p, hp⟩
    clear hB
    induction p generalizing k with
    | nil => exact ⟨.nil, Nat.zero_le _⟩
    | @cons x z y h p ih =>
      by_cases hxz : B.connectedComponentMk x = B.connectedComponentMk z
      · obtain ⟨q, hq⟩ := ih k (le_trans (by simp [List.countP_cons]) hp)
        exact ⟨q.copy hxz.symm rfl, by simpa using hq⟩
      · have hb : ¬ B.Adj x z := fun h => hxz (ConnectedComponent.sound h.reachable)
        have hp' : p.darts.countP (fun d => ¬ B.Adj d.fst d.snd) + 1 ≤ k := by
          simpa [List.countP_cons, hb] using hp
        obtain ⟨q, hq⟩ := ih (k - 1) (by omega)
        have hadj : (factorGraph W B).Adj (B.connectedComponentMk x) (B.connectedComponentMk z) :=
          ⟨hxz, x, z, h.resolve_right hb, rfl, rfl⟩
        exact ⟨.cons hadj q, by
          rw [Walk.length_cons]
          omega⟩
  · rintro ⟨q, hq⟩
    generalize hc : B.connectedComponentMk x = c at q
    generalize hd : B.connectedComponentMk y = d at q
    induction q generalizing x k with
    | nil =>
      obtain ⟨p, hp⟩ := hB (ConnectedComponent.exact (hc.trans hd.symm)) .nil
      exact ⟨p, hp.le.trans (Nat.zero_le _)⟩
    | cons h q ih =>
      obtain ⟨-, u, v, huv, hu, hv⟩ := (map_adj' _ _ _ _).1 h
      rw [Walk.length_cons] at hq
      obtain ⟨p, hp⟩ := ih v (k - 1) hv hd (by omega)
      obtain ⟨p', hp'⟩ := hB (ConnectedComponent.exact (hc.trans hu.symm))
        (.cons (Or.inl huv) p)
      refine ⟨p', hp'.le.trans ?_⟩
      rw [Walk.darts_cons, List.countP_cons]
      split_ifs <;> omega

/-- Example. An edge that is not collapsed remains. -/
theorem factorGraph_bot_adj :
    (factorGraph (⊤ : SimpleGraph Bool) ⊥).Adj (connectedComponentMk _ false)
      (connectedComponentMk _ true) := by
  refine (map_adj' _ _ _ _).2 ⟨fun h => ?_, false, true, by simp, rfl, rfl⟩
  simpa using ConnectedComponent.exact h

/-- Non-example. The ends of a path of two edges that are not collapsed are not adjacent. -/
theorem not_factorGraph_path_adj :
    ¬ (factorGraph (fromEdgeSet {s(0, 1), s(1, 2)} : SimpleGraph (Fin 3)) ⊥).Adj
      (connectedComponentMk _ 0) (connectedComponentMk _ 2) := by
  rintro ⟨-, u, v, huv, hu, hv⟩
  have hu' : u = 0 := by simpa using ConnectedComponent.exact hu
  have hv' : v = 2 := by simpa using ConnectedComponent.exact hv
  subst hu' hv'
  simp at huv

/-- Non-example. An edge whose ends are joined by a collapsed edge disappears. -/
theorem not_factorGraph_top_adj (c d : (⊤ : SimpleGraph Bool).ConnectedComponent) :
    ¬ (factorGraph (⊤ : SimpleGraph Bool) ⊤).Adj c d := by
  induction c using ConnectedComponent.ind with | h x => ?_
  induction d using ConnectedComponent.ind with | h y => ?_
  exact fun h => h.ne (ConnectedComponent.sound (connected_top.preconnected x y))

/-- Non-example. Without squares there need not be a tree: if every second edge of a hexagon is
collapsed, a triangle remains. -/
theorem not_isAcyclic_hexagon :
    ¬ (factorGraph (fromEdgeSet {s(0, 1), s(2, 3), s(4, 5)} : SimpleGraph (Fin 6))
      (fromEdgeSet {s(1, 2), s(3, 4), s(5, 0)})).IsAcyclic := by
  set B : SimpleGraph (Fin 6) := fromEdgeSet {s(1, 2), s(3, 4), s(5, 0)} with hB
  intro h
  have hf {i j : Fin 6} (h : B.connectedComponentMk i = B.connectedComponentMk j) :
      (![2, 0, 0, 1, 1, 2] : Fin 6 → Fin 3) i = (![2, 0, 0, 1, 1, 2] : Fin 6 → Fin 3) j := by
    obtain ⟨p⟩ := ConnectedComponent.exact h
    clear h
    induction p with
    | nil => rfl
    | cons h _ ih =>
      refine Eq.trans ?_ ih
      rw [hB, fromEdgeSet_adj] at h
      obtain ⟨h, -⟩ := h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
      rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  have h12 : B.connectedComponentMk 1 = B.connectedComponentMk 2 :=
    ConnectedComponent.sound (Adj.reachable (by simp [hB]))
  have h34 : B.connectedComponentMk 3 = B.connectedComponentMk 4 :=
    ConnectedComponent.sound (Adj.reachable (by simp [hB]))
  have h50 : B.connectedComponentMk 5 = B.connectedComponentMk 0 :=
    ConnectedComponent.sound (Adj.reachable (by simp [hB]))
  have n01 : B.connectedComponentMk 0 ≠ B.connectedComponentMk 1 := fun h => by simpa using hf h
  have n13 : B.connectedComponentMk 1 ≠ B.connectedComponentMk 3 := fun h => by simpa using hf h
  have n03 : B.connectedComponentMk 0 ≠ B.connectedComponentMk 3 := fun h => by simpa using hf h
  have a01 : (factorGraph (fromEdgeSet {s(0, 1), s(2, 3), s(4, 5)}) B).Adj
      (B.connectedComponentMk 0) (B.connectedComponentMk 1) := ⟨n01, 0, 1, by simp, rfl, rfl⟩
  have a13 : (factorGraph (fromEdgeSet {s(0, 1), s(2, 3), s(4, 5)}) B).Adj
      (B.connectedComponentMk 1) (B.connectedComponentMk 3) :=
    ⟨n13, 2, 3, by simp, h12.symm, rfl⟩
  have a03 : (factorGraph (fromEdgeSet {s(0, 1), s(2, 3), s(4, 5)}) B).Adj
      (B.connectedComponentMk 0) (B.connectedComponentMk 3) :=
    ⟨n03, 5, 4, by simp, h50, h34.symm⟩
  have hp := (h.subsingleton_path _ _).elim (Path.singleton a03)
    ⟨.cons a01 (.cons a13 .nil), by simp [n01, n13, n03]⟩
  have := congrArg (fun p => p.1.length) hp
  simp [Path.singleton] at this

end Published3.SquareComplex.FactorGraphSanity
