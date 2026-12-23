import Canon.Topology.ThreeManifold.HomologyCobordism.Filtration

noncomputable section

open Set unitInterval
open scoped Manifold

namespace OrderedLabeledGraph

variable {Λ : Type*} [AddCommGroup Λ]

/-- Legs with a third leg ranked strictly between them are not an STU-like pair. -/
theorem not_isSTULike_of_between {D D' D'' : OrderedLabeledGraph Λ} {v v' w : D.graph.HalfEdge}
    (hw : D.graph.rot w = w) (h₁ : D.rank v < D.rank w) (h₂ : D.rank w < D.rank v') :
    ¬ D.IsSTULike D' D'' v v' := by
  rintro ⟨-, -, -, -, hc, -⟩
  rcases hc w hw with h | h <;> omega

/-- The graph `D''` of an STU-like triple has exactly two half-edges fewer than `D` (the legs are
removed and their edges joined, no vertex is added). -/
theorem card_halfEdge_of_isSTULike {D D' D'' : OrderedLabeledGraph Λ} {v v' : D.graph.HalfEdge}
    (h : D.IsSTULike D' D'' v v') :
    Fintype.card D''.graph.HalfEdge + 2 = Fintype.card D.graph.HalfEdge := by
  obtain ⟨-, -, hlt, -, -, -, e, he, hr, -⟩ := h
  have hne : v' ≠ v := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hmap : Finset.univ.map ⟨e, he⟩ = (Finset.univ.erase v).erase v' := by
    ext h
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_erase, and_true]
    rw [hr h, and_comm]
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map, Finset.card_univ, Finset.card_erase_of_mem (by simp [hne]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
  have : 1 < Fintype.card D.graph.HalfEdge :=
    Fintype.one_lt_card_iff.2 ⟨v, v', hne.symm⟩
  omega

end OrderedLabeledGraph

namespace HomologyCobordism

variable {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} {k : ℕ}

/-- STU-like in `A_k(Σ)`: `D - D' = (a·b) D''`, `a, b` the labels of the smaller and larger leg. -/
theorem graphGroup_stuLike {D D' D'' : GraphGenerator Λ k} {v v' : D.1.graph.HalfEdge}
    (h : D.1.IsSTULike D'.1 D''.1 v v') :
    (QuotientAddGroup.mk (.of D) : GraphGroup Λ ω k) - QuotientAddGroup.mk (.of D') =
      ω (D.1.label v) (D.1.label v') • QuotientAddGroup.mk (.of D'') := by
  have h0 := (QuotientAddGroup.eq_zero_iff (N := AddSubgroup.closure (graphRelators Λ ω k))
    (.of D - .of D' - ω (D.1.label v) (D.1.label v') • .of D'')).2
    (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨D, D', D'', v, v', h, rfl⟩)))
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul] at h0
  exact sub_eq_zero.1 h0

/-- Multilinearity in `A_k(Σ)`: the class is additive in the label of a leg. -/
theorem graphGroup_relabel_add (D : GraphGenerator Λ k) (u : D.1.graph.HalfEdge)
    (hu : D.1.graph.rot u = u ∧ D.1.graph.foot u = none) (a b : Λ) :
    (QuotientAddGroup.mk (.of ⟨D.1.relabel u hu (a + b), D.2⟩) : GraphGroup Λ ω k) =
      QuotientAddGroup.mk (.of ⟨D.1.relabel u hu a, D.2⟩) +
        QuotientAddGroup.mk (.of ⟨D.1.relabel u hu b, D.2⟩) := by
  have h0 := (QuotientAddGroup.eq_zero_iff (N := AddSubgroup.closure (graphRelators Λ ω k))
    (.of ⟨D.1.relabel u hu (a + b), D.2⟩ - .of ⟨D.1.relabel u hu a, D.2⟩ -
      .of ⟨D.1.relabel u hu b, D.2⟩)).2
    (AddSubgroup.subset_closure (Or.inr ⟨D, u, hu, a, b, rfl⟩))
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h0
  exact h0

/-- Figure 49 in the closed `A_k(Σ)`: `Σᵢ D_{xᵢ,yᵢ} = 0` for a symplectic basis and a generator
whose two smallest legs meet at one trivalent vertex. -/
theorem closedGraphGroup_figure49 {g : ℕ} {x y : Fin g → Λ}
    (hli : LinearIndependent ℤ (Sum.elim x y))
    (hsp : Submodule.span ℤ (range (Sum.elim x y)) = ⊤)
    (hω : ∀ i j, ω (x i) (x j) = 0 ∧ ω (y i) (y j) = 0 ∧ ω (x i) (y j) = if i = j then 1 else 0)
    (D : GraphGenerator Λ k) (v v' : D.1.graph.HalfEdge)
    (hv : D.1.graph.rot v = v ∧ D.1.graph.foot v = none)
    (hv' : D.1.graph.rot v' = v' ∧ D.1.graph.foot v' = none) (hlt : D.1.rank v < D.1.rank v')
    (hvert : D.1.graph.rot (D.1.graph.pair v) = D.1.graph.pair v')
    (hmin : ∀ w, D.1.graph.rot w = w → w ≠ v → w ≠ v' → D.1.rank v' < D.1.rank w) :
    (QuotientAddGroup.mk (∑ i, (QuotientAddGroup.mk
      (.of ⟨(D.1.relabel v hv (x i)).relabel v' hv' (y i), D.2⟩) : GraphGroup Λ ω k)) :
        ClosedGraphGroup Λ ω k) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
    ⟨g, x, y, D, v, v', hv, hv', hli, hsp, hω, hlt, hvert, hmin, rfl⟩)

/-- Genus zero (`Λ = 0`): there is no Figure 49 relation, the closed and non-closed groups agree. -/
theorem closure_figure49Relators_eq_bot [Subsingleton Λ] :
    AddSubgroup.closure (figure49Relators Λ ω k) = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 ?_
  rintro z ⟨g, x, y, D, v, v', hv, hv', hli, -, -, -, -, -, rfl⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · exact absurd (Subsingleton.elim _ _) (hli.ne_zero (Sum.inl ⟨0, hg⟩))

end HomologyCobordism

namespace OrderedLabeledGraph

/-- The tripod on `α = ∅`: half-edges `0, 1, 2` at the trivalent vertex, legs `3, 4, 5`
(edges `i — i+3`), no feet. -/
def tripodGraph : UniTrivalentGraph Empty where
  HalfEdge := Fin 6
  pair := ![3, 4, 5, 0, 1, 2]
  pair_pair := by decide
  pair_ne := by decide
  rot := ![1, 2, 0, 3, 4, 5]
  rot_rot_rot := by decide
  foot _ := none
  rot_eq_of_foot _ _ h := nomatch h
  foot_injective _ _ _ h := nomatch h

/-- The Y-graph with legs `3 < 4 < 5` labelled `a, b, c` (rank = half-edge index). -/
def yGraph {Λ : Type*} [AddCommGroup Λ] (a b c : Λ) : OrderedLabeledGraph Λ where
  graph := tripodGraph
  label := ![0, 0, 0, a, b, c]
  label_eq_zero h hh := by
    change Fin 6 at h
    fin_cases h <;> simp_all [tripodGraph]
  rank h := (h : Fin 6).val
  rank_injOn _ _ _ _ e := Fin.ext e

/-- The Y-graph over `Λ = ℤ² = H₁(Σ_{1,1}; ℤ)`, legs labelled `x < y < x + y` (`x, y` the
standard basis): a degree-1 generator of Habiro's `A_1(Σ_{1,1})`. -/
def yGraphTorus : OrderedLabeledGraph (Fin 2 → ℤ) :=
  yGraph (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1 + Pi.single 1 1)

/-- Sanity: every half-edge of the tripod is joined to every other one. -/
theorem tripodGraph_connected (h h' : tripodGraph.HalfEdge) :
    Relation.ReflTransGen (fun a b => b = tripodGraph.pair a ∨ b = tripodGraph.rot a) h h' := by
  let R := fun a b : Fin 6 => b = tripodGraph.pair a ∨ b = tripodGraph.rot a
  have t : ∀ a b : Fin 6, R a b → Relation.ReflTransGen R a b := fun _ _ => .single
  have h20 : Relation.ReflTransGen R 2 0 := t 2 0 (.inr rfl)
  have h10 : Relation.ReflTransGen R 1 0 := (t 1 2 (.inr rfl)).trans h20
  have h01 : Relation.ReflTransGen R 0 1 := t 0 1 (.inr rfl)
  have h02 : Relation.ReflTransGen R 0 2 := h01.trans (t 1 2 (.inr rfl))
  have to0 : ∀ x : Fin 6, Relation.ReflTransGen R x 0 := by
    intro x
    fin_cases x
    · exact .refl
    · exact h10
    · exact h20
    · exact t 3 0 (.inl rfl)
    · exact (t 4 1 (.inl rfl)).trans h10
    · exact (t 5 2 (.inl rfl)).trans h20
  have from0 : ∀ x : Fin 6, Relation.ReflTransGen R 0 x := by
    intro x
    fin_cases x
    · exact .refl
    · exact h01
    · exact h02
    · exact t 0 3 (.inl rfl)
    · exact h01.trans (t 1 4 (.inl rfl))
    · exact h02.trans (t 2 5 (.inl rfl))
  exact (to0 h).trans (from0 h')

/-- Sanity: the Y-graph has one trivalent vertex and no feet, so A-degree `1`. -/
theorem yGraph_aDegree {Λ : Type*} [AddCommGroup Λ] (a b c : Λ) :
    (yGraph a b c).graph.aDegree = 1 :=
  (by decide : tripodGraph.aDegree = 1)

end OrderedLabeledGraph

namespace HomologyCobordism

variable {Λ : Type*} [AddCommGroup Λ]

/-- The Y-graph as a generator of `A_1(Σ)`. -/
def yGenerator (a b c : Λ) : GraphGenerator Λ 1 :=
  ⟨OrderedLabeledGraph.yGraph a b c, fun h => ⟨(0 : Fin 6),
    (by decide : (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) 0 ≠ 0),
    OrderedLabeledGraph.tripodGraph_connected h _⟩, OrderedLabeledGraph.yGraph_aDegree a b c⟩

/-- The empty graph on `∅`. -/
def emptyGraph : UniTrivalentGraph Empty where
  HalfEdge := Fin 0
  pair := id
  pair_pair _ := rfl
  pair_ne h := h.elim0
  rot := id
  rot_rot_rot _ := rfl
  foot _ := none
  rot_eq_of_foot _ _ h := nomatch h
  foot_injective _ _ _ h := nomatch h

/-- The empty graph as a generator of `A_0(Σ)` (vacuously allowable and connected). -/
def emptyGenerator : GraphGenerator Λ 0 :=
  ⟨⟨⟨emptyGraph, fun h => (h : Fin 0).elim0, fun h => (h : Fin 0).elim0⟩,
    fun h => (h : Fin 0).elim0, fun h => (h : Fin 0).elim0⟩,
    fun h => (h : Fin 0).elim0, (by decide : emptyGraph.aDegree = 0)⟩

/-- `[D] ↦ 1` if `D` has no half-edges, else `0`; it kills every relator (each one but the
isomorphism relator names a half-edge of each of its graphs). -/
def emptyCount (Λ : Type*) [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ) (k : ℕ) :
    GraphGroup Λ ω k →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun D : GraphGenerator Λ k =>
      if Fintype.card D.1.graph.HalfEdge = 0 then (1 : ℤ) else 0) <| by
    rw [AddSubgroup.closure_le]
    have z : ∀ D : GraphGenerator Λ k, Nonempty D.1.graph.HalfEdge →
        (if Fintype.card D.1.graph.HalfEdge = 0 then (1 : ℤ) else 0) = 0 :=
      fun D h => if_neg Fintype.card_ne_zero
    rintro x ((((⟨D, D', e, -, -, rfl⟩ | ⟨D, D', u, -, h, rfl⟩) |
      ⟨D, D', D'', u, -, -, -, -, h', h'', rfl⟩) | ⟨D, D', D'', v, v', h, rfl⟩) |
      ⟨D₀, u, hu, a, b, rfl⟩)
    · simp [Fintype.card_congr e]
    · have : Nonempty D'.1.graph.HalfEdge := by rw [h]; exact ⟨u⟩
      simp [z D ⟨u⟩]
    · have h1 : Nonempty D'.1.graph.HalfEdge := by rw [h']; exact ⟨u⟩
      have h2 : Nonempty D''.1.graph.HalfEdge := by rw [h'']; exact ⟨u⟩
      simp [z D ⟨u⟩]
    · obtain ⟨-, -, -, hne, -, ⟨e', -⟩, e'', -, hr, -⟩ := h
      have h1 : Nonempty D'.1.graph.HalfEdge := ⟨e' v⟩
      have h2 : Nonempty D''.1.graph.HalfEdge := by
        obtain ⟨t, -⟩ := (hr (D.1.graph.pair v)).2 ⟨D.1.graph.pair_ne v, hne⟩
        exact ⟨t⟩
      simp [z D ⟨v⟩]
    · have : ∀ c, Nonempty (⟨D₀.1.relabel u hu c, D₀.2⟩ : GraphGenerator Λ k).1.graph.HalfEdge :=
        fun _ => ⟨u⟩
      simp

/-- In the degenerate case `k = 0`, the relators do not collapse `A_0(Σ)`: the class of the empty
graph is nonzero (`A_0(Σ) ≅ ℤ`, generated by it). -/
theorem graphGroup_zero_nontrivial (ω : Λ →+ Λ →+ ℤ) : Nontrivial (GraphGroup Λ ω 0) := by
  refine ⟨⟨QuotientAddGroup.mk (.of emptyGenerator), 0, fun h => ?_⟩⟩
  have := congrArg (emptyCount Λ ω 0) h
  simp [emptyCount, emptyGenerator, emptyGraph] at this

end HomologyCobordism

