import Canon.Published3.Graph.ExtendedDynkin
import Canon.PrincipalGraph.Dynkin.Sanity
import Canon.Lemmas.Checks.AffineDynkin

/-!
# Tests for the extended and the infinite Dynkin diagrams

* both notions depend on the underlying graph alone;
* the extended diagrams are exactly the finite connected graphs without loops whose norm is `2`,
  the infinite diagrams the infinite ones;
* the smallest diagrams, and the numbers of vertices that occur;
* the finite Dynkin diagrams, a graph with a loop and a disconnected graph are none of them.
-/

namespace Published3.ExtendedDynkinSanity

universe u v

open PointedGraph

variable {V : Type u} {W : Type v}

/-- The notion of an extended diagram depends on the underlying graph alone. -/
theorem isExtendedDynkinDiagram_congr {G : PointedGraph V} {H : PointedGraph W}
    (h : G.UnderlyingIsomorphic H) : IsExtendedDynkinDiagram G ↔ IsExtendedDynkinDiagram H := by
  have key : ∀ {X : Type} (K : PointedGraph X),
      G.UnderlyingIsomorphic K ↔ H.UnderlyingIsomorphic K :=
    fun K => ⟨h.symm.trans, h.trans⟩
  simp only [IsExtendedDynkinDiagram, key]

/-- The notion of an infinite diagram depends on the underlying graph alone. -/
theorem isInfiniteDynkinDiagram_congr {G : PointedGraph V} {H : PointedGraph W}
    (h : G.UnderlyingIsomorphic H) : IsInfiniteDynkinDiagram G ↔ IsInfiniteDynkinDiagram H := by
  have key : ∀ {X : Type} (K : PointedGraph X),
      G.UnderlyingIsomorphic K ↔ H.UnderlyingIsomorphic K :=
    fun K => ⟨h.symm.trans, h.trans⟩
  simp only [IsInfiniteDynkinDiagram, key]

/-- Connectedness depends on the underlying graph alone. -/
theorem isConnected_of_underlyingIsomorphic {G : PointedGraph V} {H : PointedGraph W}
    (h : G.UnderlyingIsomorphic H) (hH : H.IsConnected) : G.IsConnected := by
  obtain ⟨e, he⟩ := h
  let f : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0) ≃g
      (SimpleGraph.fromRel fun v w => H.adj v w ≠ 0) :=
    ⟨e, by intro a b; simp [SimpleGraph.fromRel_adj, he]⟩
  exact f.connected_iff.2 hH

/-- A graph with the underlying graph of one without loops has no loops. -/
theorem adj_self_of_underlyingIsomorphic {G : PointedGraph V} {H : PointedGraph W}
    (h : G.UnderlyingIsomorphic H) (hH : ∀ w, H.adj w w = 0) (v : V) : G.adj v v = 0 := by
  obtain ⟨e, he⟩ := h
  rw [← he, hH]

/-- Extended diagrams are finite and connected and have no loops. -/
theorem IsExtendedDynkinDiagram.finite_connected_loopless {G : PointedGraph V}
    (h : IsExtendedDynkinDiagram G) : Finite V ∧ G.IsConnected ∧ ∀ v, G.adj v v = 0 := by
  have key : ∀ {m : ℕ} {H : PointedGraph (Fin m)}, G.UnderlyingIsomorphic H → H.IsConnected →
      (∀ w, H.adj w w = 0) → Finite V ∧ G.IsConnected ∧ ∀ v, G.adj v v = 0 :=
    fun hi hc h0 => ⟨let ⟨e, _⟩ := hi; Finite.of_equiv _ e.symm,
      isConnected_of_underlyingIsomorphic hi hc, adj_self_of_underlyingIsomorphic hi h0⟩
  rcases h with ⟨n, hn, hi⟩ | ⟨n, hn, hi⟩ | hi | hi | hi
  · refine key hi (isConnected_affineDynkinA n) fun w => ?_
    have hw : w ≠ w + 1 := by simp; omega
    simp [affineDynkinA, hw]
  · exact key hi (isConnected_affineDynkinD hn) fun w => by
      simp [affineDynkinD, ofSimpleGraph_adj]
  · exact key hi affineDynkinE_trees.1.1 (by decide)
  · exact key hi affineDynkinE_trees.2.1.1 (by decide)
  · exact key hi affineDynkinE_trees.2.2.1 (by decide)

/-- Infinite diagrams have infinitely many vertices, are connected and have no loops. -/
theorem IsInfiniteDynkinDiagram.infinite_connected_loopless {G : PointedGraph V}
    (h : IsInfiniteDynkinDiagram G) : Infinite V ∧ G.IsConnected ∧ ∀ v, G.adj v v = 0 := by
  have key : ∀ {X : Type} [Infinite X] {H : PointedGraph X}, G.UnderlyingIsomorphic H →
      H.IsConnected → (∀ w, H.adj w w = 0) → Infinite V ∧ G.IsConnected ∧ ∀ v, G.adj v v = 0 :=
    fun hi hc h0 => ⟨let ⟨e, _⟩ := hi; Infinite.of_injective _ e.symm.injective,
      isConnected_of_underlyingIsomorphic hi hc, adj_self_of_underlyingIsomorphic hi h0⟩
  rcases h with hi | hi | hi
  · exact key hi isConnected_infinite.1 fun w => by simp [dynkinAInfty_adj]
  · exact key hi isConnected_infinite.2.1 fun w => by
      rw [dynkinAInftyInfty_adj, if_neg (by omega)]
  · exact key hi isConnected_infinite.2.2 fun w => by
      simp [dynkinDInfty, ofSimpleGraph_adj]

/-- **The extended diagrams are the finite connected graphs of norm two.** -/
theorem isExtendedDynkinDiagram_iff_graphNorm (G : PointedGraph V) :
    IsExtendedDynkinDiagram G ↔
      Finite V ∧ G.IsConnected ∧ (∀ v, G.adj v v = 0) ∧ G.graphNorm = 2 := by
  constructor
  · intro h
    obtain ⟨hf, hc, h0⟩ := IsExtendedDynkinDiagram.finite_connected_loopless h
    exact ⟨hf, hc, h0, (Checks.AffineDynkin.graphNorm_eq_two_iff G h0 hc).2 (.inl h)⟩
  · rintro ⟨hf, hc, h0, hn⟩
    refine ((Checks.AffineDynkin.graphNorm_eq_two_iff G h0 hc).1 hn).resolve_right fun h => ?_
    have := (IsInfiniteDynkinDiagram.infinite_connected_loopless h).1
    exact not_finite V

/-- **The infinite diagrams are the infinite connected graphs of norm two.** -/
theorem isInfiniteDynkinDiagram_iff_graphNorm (G : PointedGraph V) :
    IsInfiniteDynkinDiagram G ↔
      Infinite V ∧ G.IsConnected ∧ (∀ v, G.adj v v = 0) ∧ G.graphNorm = 2 := by
  constructor
  · intro h
    obtain ⟨hf, hc, h0⟩ := IsInfiniteDynkinDiagram.infinite_connected_loopless h
    exact ⟨hf, hc, h0, (Checks.AffineDynkin.graphNorm_eq_two_iff G h0 hc).2 (.inr h)⟩
  · rintro ⟨hf, hc, h0, hn⟩
    refine ((Checks.AffineDynkin.graphNorm_eq_two_iff G h0 hc).1 hn).resolve_left fun h => ?_
    have := (IsExtendedDynkinDiagram.finite_connected_loopless h).1
    exact not_finite V

/-- The triangle is an extended diagram. -/
theorem isExtendedDynkinDiagram_triangle :
    IsExtendedDynkinDiagram (⟨fun v w => if v = w then 0 else 1, by decide, 0⟩ :
      PointedGraph (Fin 3)) :=
  .inl ⟨2, by decide, Equiv.refl _, by decide⟩

/-- The double edge, the star with four rays, the path forked at both ends on six vertices and the
three exceptional trees are extended diagrams. -/
theorem isExtendedDynkinDiagram_small :
    IsExtendedDynkinDiagram (⟨fun v w => if v = w then 0 else 2, by decide, 0⟩ :
        PointedGraph (Fin 2)) ∧
      IsExtendedDynkinDiagram (⟨fun v w => if v ≠ w ∧ (v = 1 ∨ w = 1) then 1 else 0, by decide, 1⟩ :
        PointedGraph (Fin 5)) ∧
      IsExtendedDynkinDiagram (affineDynkinD 5) ∧ IsExtendedDynkinDiagram affineDynkinE6 ∧
      IsExtendedDynkinDiagram affineDynkinE7 ∧ IsExtendedDynkinDiagram affineDynkinE8 :=
  ⟨.inl ⟨1, le_rfl, Equiv.refl _, by decide⟩, .inr (.inl ⟨4, le_rfl, Equiv.refl _, by decide⟩),
    .inr (.inl ⟨5, by decide, UnderlyingIsomorphic.refl _⟩),
    .inr (.inr (.inl (UnderlyingIsomorphic.refl _))),
    .inr (.inr (.inr (.inl (UnderlyingIsomorphic.refl _)))),
    .inr (.inr (.inr (.inr (UnderlyingIsomorphic.refl _))))⟩

/-- A finite graph with a positive vector `x` such that `A x < 2 x` everywhere is no extended
diagram. -/
theorem not_isExtendedDynkinDiagram_of_lt [Fintype V] (G : PointedGraph V) (x : V → ℕ)
    (hx : ∀ v, 0 < x v) (h : ∀ v, ∑ w, G.adj v w * x w < 2 * x v) :
    ¬ IsExtendedDynkinDiagram G := fun hG =>
  ((SmallNormGraph.Subharmonic.graphNorm_lt ⟨x, hx, h⟩ G ⟨Equiv.refl V, fun _ _ => rfl⟩).ne)
    ((isExtendedDynkinDiagram_iff_graphNorm G).1 hG).2.2.2

/-- A single vertex is no extended diagram. -/
theorem not_isExtendedDynkinDiagram_point :
    ¬ IsExtendedDynkinDiagram (⟨fun _ _ => 0, fun _ _ => rfl, 0⟩ : PointedGraph (Fin 1)) :=
  not_isExtendedDynkinDiagram_of_lt _ ![1] (by decide) (by decide)

/-- The path with four vertices is no extended diagram. -/
theorem not_isExtendedDynkinDiagram_path : ¬ IsExtendedDynkinDiagram (dynkinTypeA 4) :=
  not_isExtendedDynkinDiagram_of_lt _ ![4, 6, 6, 4] (by decide) (by decide)

/-- The Dynkin diagrams `A₅`, `D₅`, `E₆`, `E₇` and `E₈` are no extended diagrams. -/
theorem not_isExtendedDynkinDiagram_dynkin :
    ¬ IsExtendedDynkinDiagram (dynkinTypeA 5) ∧ ¬ IsExtendedDynkinDiagram (dynkinTypeD 5) ∧
      ¬ IsExtendedDynkinDiagram (dynkinTypeE 6) ∧ ¬ IsExtendedDynkinDiagram (dynkinTypeE 7) ∧
      ¬ IsExtendedDynkinDiagram (dynkinTypeE 8) :=
  ⟨not_isExtendedDynkinDiagram_of_lt _ ![5, 8, 9, 8, 5] (by decide) (by decide),
    not_isExtendedDynkinDiagram_of_lt _ ![16, 30, 42, 22, 22] (by decide) (by decide),
    not_isExtendedDynkinDiagram_of_lt _ ![16, 30, 42, 30, 16, 22] (by decide) (by decide),
    not_isExtendedDynkinDiagram_of_lt _ ![27, 52, 75, 96, 66, 34, 49] (by decide) (by decide),
    not_isExtendedDynkinDiagram_of_lt _ ![58, 114, 168, 220, 270, 182, 92, 136]
      (by decide) (by decide)⟩

/-- Every vertex of an extended diagram is the end of at most four edges, so the star with five
rays is none. -/
theorem not_isExtendedDynkinDiagram_star :
    ¬ IsExtendedDynkinDiagram (⟨fun v w => if v ≠ w ∧ (v = 0 ∨ w = 0) then 1 else 0, by decide, 0⟩ :
      PointedGraph (Fin 6)) := by
  rintro (⟨n, hn, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩)
  · have hc := Fintype.card_congr e
    simp only [Fintype.card_fin] at hc
    obtain rfl : n = 5 := by omega
    have h := e.sum_comp fun w => (affineDynkinA 5).adj (e 0) w
    simp only [he] at h
    generalize e 0 = v at h
    revert v
    decide
  · have hc := Fintype.card_congr e
    simp only [Fintype.card_fin] at hc
    obtain rfl : n = 5 := by omega
    have h := e.sum_comp fun w => (affineDynkinD 5).adj (e 0) w
    simp only [he] at h
    generalize e 0 = v at h
    revert v
    decide
  all_goals exact absurd (Fintype.card_congr e) (by decide)

/-- The one-sided path is an infinite diagram, wherever it is pointed. -/
theorem isInfiniteDynkinDiagram_dynkinAInfty (b : ℕ) :
    IsInfiniteDynkinDiagram { dynkinAInfty with base := b } :=
  .inl ⟨Equiv.refl _, fun _ _ => rfl⟩

/-- The two-sided infinite path and the forked path are infinite diagrams. -/
theorem isInfiniteDynkinDiagram_examples :
    IsInfiniteDynkinDiagram dynkinAInftyInfty ∧ IsInfiniteDynkinDiagram dynkinDInfty :=
  ⟨.inr (.inl (UnderlyingIsomorphic.refl _)), .inr (.inr (UnderlyingIsomorphic.refl _))⟩

/-- No finite graph is an infinite diagram. -/
theorem not_isInfiniteDynkinDiagram_of_finite (n : ℕ) (G : PointedGraph (Fin n)) :
    ¬ IsInfiniteDynkinDiagram G := fun h =>
  have := (IsInfiniteDynkinDiagram.infinite_connected_loopless h).1
  not_finite (Fin n)

/-- An infinite path that begins with a double edge is no infinite diagram. -/
theorem not_isInfiniteDynkinDiagram_double :
    ¬ IsInfiniteDynkinDiagram (⟨fun i j => if i + 1 = j ∨ j + 1 = i then
      (if i + j = 1 then 2 else 1) else 0, fun i j => by simp only [or_comm, add_comm], 0⟩ :
        PointedGraph ℕ) := by
  have hle : ∀ {X : Type} (H : SimpleGraph X) [DecidableRel H.Adj] (b v w : X),
      (ofSimpleGraph H b).adj v w ≠ 2 := fun H _ b v w => by
    rw [ofSimpleGraph_adj]; split_ifs <;> decide
  rintro (⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩) <;> exact hle _ _ _ _ (he 0 1)

end Published3.ExtendedDynkinSanity
