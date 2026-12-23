/-
Tests for blocks and block-decomposable quivers.
-/
import Canon.Cluster.MutationFinite
import Canon.Published3.Cluster.BlockDecomposable
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Tests for block-decomposable quivers
-/

namespace Published3.Cluster

open Finset

variable {V ι : Type*}

/-! ### The blocks -/

/-- No block has a loop. -/
theorem BlockType.arrows_self (t : BlockType) (a : Fin t.card) : t.arrows a a = 0 := by
  revert a
  cases t <;> decide

/-- Two vertices of a block are joined by at most one edge. -/
theorem BlockType.arrows_add_arrows_le_one (t : BlockType) (a b : Fin t.card) :
    t.arrows a b + t.arrows b a ≤ 1 := by
  revert a b
  cases t <;> decide

/-- The numbers of vertices, edges and outlets of the blocks. -/
theorem BlockType.numbers :
    ([.I, .II, .IIIa, .IIIb, .IV, .V].map fun t : BlockType =>
      (t.card, ∑ a, ∑ b, t.arrows a b, t.outlets.card)) =
        [(2, 1, 2), (3, 3, 3), (3, 2, 1), (3, 2, 1), (4, 5, 2), (5, 8, 1)] := by
  decide

/-- The numbers of the outlets of the blocks. -/
theorem BlockType.image_outlets :
    (outlets .I).image Fin.val = {0, 1} ∧ (outlets .II).image Fin.val = {0, 1, 2} ∧
      (outlets .IIIa).image Fin.val = {0} ∧ (outlets .IIIb).image Fin.val = {0} ∧
      (outlets .IV).image Fin.val = {0, 1} ∧ (outlets .V).image Fin.val = {0} := by
  decide

/-- The outlets of a block are the vertices at which most edges meet. -/
theorem BlockType.mem_outlets_iff (t : BlockType) (a : Fin t.card) :
    a ∈ t.outlets ↔
      ∀ b, ∑ c, (t.arrows b c + t.arrows c b) ≤ ∑ c, (t.arrows a c + t.arrows c a) := by
  revert a
  cases t <;> decide

/-- Blocks of different types are not isomorphic. -/
theorem BlockType.eq_of_equiv {t t' : BlockType} (e : Fin t.card ≃ Fin t'.card)
    (h : ∀ a b, t.arrows a b = t'.arrows (e a) (e b)) : t = t' := by
  have h1 : ∑ a, (∑ b, t.arrows b a) ^ 2 = ∑ a, (∑ b, t'.arrows b a) ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun a => ?_
    congr 1
    exact Fintype.sum_equiv e _ _ fun b => h b a
  revert h1
  cases t <;> cases t' <;> decide

/-- The type and the outlets of a block are determined by the graph: an isomorphism of blocks takes
outlets to outlets. -/
theorem IsBlock.unique {t t' : BlockType} {Γ : V → V → ℕ} {e : V ≃ Fin t.card}
    {e' : V ≃ Fin t'.card} (he : ∀ u v, Γ u v = t.arrows (e u) (e v))
    (he' : ∀ u v, Γ u v = t'.arrows (e' u) (e' v)) :
    t = t' ∧ ∀ v, e v ∈ t.outlets ↔ e' v ∈ t'.outlets := by
  have key : ∀ a b, t.arrows a b = t'.arrows (e' (e.symm a)) (e' (e.symm b)) := fun a b => by
    rw [← he', he, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨BlockType.eq_of_equiv (e.symm.trans e') key, fun v => ?_⟩
  · rw [BlockType.mem_outlets_iff, BlockType.mem_outlets_iff]
    have h2 : ∀ a, ∑ c, (t.arrows a c + t.arrows c a) =
        ∑ c, (t'.arrows (e' (e.symm a)) c + t'.arrows c (e' (e.symm a))) := fun a =>
      Fintype.sum_equiv (e.symm.trans e') _ _ fun c => by rw [key, key]; rfl
    refine ⟨fun h b => ?_, fun h b => ?_⟩
    · simpa [h2] using h (e (e'.symm b))
    · simpa [h2] using h (e' (e.symm b))

/-- Two edges out of a vertex are a block of type IIIb, and two edges into it one of type IIIa. -/
theorem isBlock_two_edges : (IsBlock .IIIb fun u v : Fin 3 => if u = 0 ∧ v ≠ 0 then 1 else 0) ∧
    IsBlock .IIIa fun u v : Fin 3 => if u ≠ 0 ∧ v = 0 then 1 else 0 :=
  ⟨⟨Equiv.refl _, by decide⟩, Equiv.refl _, by decide⟩

/-- The oriented triangle is a block of type II. -/
theorem isBlock_triangle : IsBlock .II fun u v : Fin 3 => if v = u + 1 then 1 else 0 :=
  ⟨Equiv.refl _, by decide⟩

/-- An edge is no block of type II. -/
theorem not_isBlock_edge : ¬ IsBlock .II fun u v : Fin 2 => if u < v then 1 else 0 := by
  rintro ⟨e, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

/-- The triangle `0 → 1 → 2` with the edge `0 → 2` is no block. -/
theorem not_isBlock_transitive (t : BlockType) :
    ¬ IsBlock t fun u v : Fin 3 => if u < v then 1 else 0 := by
  rintro ⟨e, he⟩
  have h1 : ∑ u : Fin 3, ∑ v : Fin 3, (if u < v then 1 else 0) = ∑ a, ∑ b, t.arrows a b :=
    Fintype.sum_equiv e _ _ fun u => Fintype.sum_equiv e _ _ fun v => he u v
  have h2 : ∑ u : Fin 3, (∑ v : Fin 3, (if u < v then 1 else 0)) ^ 2 =
      ∑ a, (∑ b, t.arrows a b) ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun u => ?_
    congr 1
    exact Fintype.sum_equiv e _ _ fun v => he u v
  revert h1 h2
  cases t <;> decide

/-! ### Gluing -/

variable [DecidableEq V]

omit [DecidableEq V] in
theorem Block.mem_vertices {b : Block V} {v : V} : v ∈ b.vertices ↔ ∃ a, b.vertex a = v := by
  simp [Block.vertices]

omit [DecidableEq V] in
theorem Block.vertex_mem_outlets {b : Block V} {a : Fin b.type.card} :
    b.vertex a ∈ b.outlets ↔ a ∈ b.type.outlets := by
  simp [Block.outlets]

/-- A gluing of blocks is the same as a partial matching of their outlets that never matches two
outlets of the same block: an involution `m` of the disjoint union of the blocks, whose fixed points
are the vertices that are not matched.  Two vertices become the same one when `m` exchanges them. -/
theorem isGluing_iff (B : ι → Block V) : IsGluing B ↔
    ∃ m : (i : ι) × Fin (B i).type.card → (i : ι) × Fin (B i).type.card,
      (∀ x, m (m x) = x) ∧ (∀ x, m x ≠ x → x.2 ∈ (B x.1).type.outlets ∧ (m x).1 ≠ x.1) ∧
      ∀ x y, (B x.1).vertex x.2 = (B y.1).vertex y.2 ↔ y = x ∨ y = m x := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    have hf : ∀ x y : (i : ι) × Fin (B i).type.card, y ≠ x →
        (B x.1).vertex x.2 = (B y.1).vertex y.2 → y.1 ≠ x.1 := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hne h (rfl : j = i)
      exact hne (congrArg (Sigma.mk j) ((B j).vertex.injective h).symm)
    have hu : ∀ x y z : (i : ι) × Fin (B i).type.card, y ≠ x → z ≠ x →
        (B x.1).vertex x.2 = (B y.1).vertex y.2 → (B x.1).vertex x.2 = (B z.1).vertex z.2 →
        y = z := by
      intro x y z hy hz hxy hxz
      by_contra hyz
      have := h2 x.1 y.1 z.1 (hf x y hy hxy).symm
        (hf z y hyz (hxz.symm.trans hxy)).symm.symm (hf x z hz hxz)
      have hmem : (B x.1).vertex x.2 ∈ (B x.1).vertices ∩ (B y.1).vertices ∩ (B z.1).vertices := by
        simp only [mem_inter, Block.mem_vertices]
        exact ⟨⟨⟨_, rfl⟩, ⟨_, hxy.symm⟩⟩, ⟨_, hxz.symm⟩⟩
      rw [this] at hmem
      simp at hmem
    let m : (i : ι) × Fin (B i).type.card → (i : ι) × Fin (B i).type.card := fun x =>
      if h : ∃ y, y ≠ x ∧ (B x.1).vertex x.2 = (B y.1).vertex y.2 then h.choose else x
    have hm : ∀ x y, y ≠ x → (B x.1).vertex x.2 = (B y.1).vertex y.2 → m x = y := by
      intro x y hne h
      have hex : ∃ y, y ≠ x ∧ (B x.1).vertex x.2 = (B y.1).vertex y.2 := ⟨y, hne, h⟩
      simp only [m, dif_pos hex]
      exact hu x _ _ hex.choose_spec.1 hne hex.choose_spec.2 h
    have hm' : ∀ x, m x ≠ x → (B x.1).vertex x.2 = (B (m x).1).vertex (m x).2 := by
      intro x hne
      by_cases hex : ∃ y, y ≠ x ∧ (B x.1).vertex x.2 = (B y.1).vertex y.2
      · obtain ⟨y, hy, h⟩ := hex
        rw [hm x y hy h]
        exact h
      · exact absurd (by simp only [m, dif_neg hex]) hne
    refine ⟨m, fun x => ?_, fun x hne => ⟨?_, hf x _ hne (hm' x hne)⟩, fun x y => ⟨fun h => ?_, ?_⟩⟩
    · by_cases hne : m x = x
      · rw [hne, hne]
      · exact hm _ _ (Ne.symm hne) (hm' x hne).symm
    · have := h1 x.1 (m x).1 (hf x _ hne (hm' x hne)).symm
        (mem_inter.mpr ⟨Block.mem_vertices.mpr ⟨x.2, rfl⟩,
          Block.mem_vertices.mpr ⟨(m x).2, (hm' x hne).symm⟩⟩)
      exact Block.vertex_mem_outlets.mp this
    · by_cases hne : y = x
      · exact Or.inl hne
      · exact Or.inr (hm x y hne h).symm
    · rintro (rfl | rfl)
      · rfl
      · by_cases hne : m x = x
        · rw [hne]
        · exact hm' x hne
  · rintro ⟨m, -, hm, hB⟩
    constructor
    · intro i j hij v hv
      simp only [mem_inter, Block.mem_vertices] at hv
      obtain ⟨⟨a, rfl⟩, b, hb⟩ := hv
      rcases (hB ⟨i, a⟩ ⟨j, b⟩).mp hb.symm with h | h
      · exact absurd (congrArg Sigma.fst h).symm hij
      · refine Block.vertex_mem_outlets.mpr (hm ⟨i, a⟩ fun h' => hij ?_).1
        rw [h'] at h
        exact (congrArg Sigma.fst h).symm
    · intro i j k hij hjk hki
      refine eq_empty_of_forall_notMem fun v hv => ?_
      simp only [mem_inter, Block.mem_vertices] at hv
      obtain ⟨⟨⟨a, rfl⟩, b, hb⟩, c, hc⟩ := hv
      rcases (hB ⟨i, a⟩ ⟨j, b⟩).mp hb.symm with h | h
      · exact hij (congrArg Sigma.fst h).symm
      rcases (hB ⟨i, a⟩ ⟨k, c⟩).mp hc.symm with h' | h'
      · exact hki (congrArg Sigma.fst h')
      · exact hjk (congrArg Sigma.fst (h.trans h'.symm))

/-- For every partial matching of outlets of disjoint blocks, of types `t i`, that never matches two
outlets of the same block there are blocks glued along it: the vertices are the classes of the
vertices of the disjoint blocks. -/
theorem exists_isGluing {ι : Type} (t : ι → BlockType)
    (m : (i : ι) × Fin (t i).card → (i : ι) × Fin (t i).card) (h1 : ∀ x, m (m x) = x)
    (h2 : ∀ x, m x ≠ x → x.2 ∈ (t x.1).outlets ∧ (m x).1 ≠ x.1) :
    ∃ (W : Type) (f : (i : ι) → Fin (t i).card ↪ W) (_ : DecidableEq W),
      IsGluing (fun i => ⟨t i, f i⟩) ∧ (∀ w, ∃ i a, f i a = w) ∧
      ∀ x y : (i : ι) × Fin (t i).card, f x.1 x.2 = f y.1 y.2 ↔ y = x ∨ y = m x := by
  classical
  let r : Setoid ((i : ι) × Fin (t i).card) :=
    { r := fun x y => y = x ∨ y = m x
      iseqv := ⟨fun x => Or.inl rfl, fun {x y} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (h1 x).symm, fun {x y z} h h' => by
        rcases h with rfl | rfl
        · exact h'
        · rcases h' with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (h1 x)⟩ }
  have hr : ∀ x y : (i : ι) × Fin (t i).card,
      (Quotient.mk r x = Quotient.mk r y) ↔ y = x ∨ y = m x := fun x y => Quotient.eq
  let f : (i : ι) → Fin (t i).card ↪ Quotient r := fun i =>
    ⟨fun a => Quotient.mk r ⟨i, a⟩, fun a b hab => by
      rcases (hr _ _).mp hab with h | h
      · exact (eq_of_heq (Sigma.mk.inj h).2).symm
      · by_contra hne
        refine (h2 ⟨i, a⟩ fun h' => hne ?_).2 (congrArg Sigma.fst h).symm
        rw [h'] at h
        exact (eq_of_heq (Sigma.mk.inj h).2).symm⟩
  refine ⟨Quotient r, f, inferInstance, ?_, fun w => ?_, hr⟩
  · exact (isGluing_iff _).mpr ⟨m, h1, h2, hr⟩
  · induction w using Quotient.inductionOn with
    | h x => exact ⟨x.1, x.2, rfl⟩

/-- The block of type `t` whose vertices are the numbers in the list `l`. -/
def block {n : ℕ} [NeZero n] (t : BlockType) (l : List ℕ)
    (h : ∀ a b : Fin t.card, Fin.ofNat n (l.getD a 0) = Fin.ofNat n (l.getD b 0) → a = b := by
      decide) : Block (Fin n) :=
  ⟨t, fun a => Fin.ofNat n (l.getD a 0), fun a b => h a b⟩

/-- A set of `n` elements contains the vertices of a block if it has at least two elements. -/
theorem nonempty_block_iff (n : ℕ) : Nonempty (Block (Fin n)) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨b⟩
    have h := Fintype.card_le_of_embedding b.vertex
    rw [Fintype.card_fin, Fintype.card_fin] at h
    refine le_trans ?_ h
    cases b.type <;> decide
  · exact fun h => ⟨.I, Fin.castLEEmb h⟩

/-- Two edges can be glued at a common vertex, three edges cannot. -/
theorem isGluing_edges :
    IsGluing ![block (n := 4) .I [0, 1], block .I [2, 0]] ∧
      ¬ IsGluing ![block (n := 4) .I [0, 1], block .I [2, 0], block .I [0, 3]] := by
  unfold IsGluing
  decide

/-- At the common vertex of its edges a block of type IIIa can be glued to an edge, at another
vertex it cannot. -/
theorem isGluing_fork :
    IsGluing ![block (n := 4) .IIIa [0, 1, 2], block .I [0, 3]] ∧
      ¬ IsGluing ![block (n := 4) .IIIa [0, 1, 2], block .I [1, 3]] := by
  unfold IsGluing
  decide

/-! ### Block-decomposable graphs -/

/-- A graph on `0, …, n` is connected if every vertex except `0` is joined to a smaller one. -/
theorem connected_fromRel {n : ℕ} {r : Fin (n + 1) → Fin (n + 1) → Prop}
    (h : ∀ v, v ≠ 0 → ∃ u, u < v ∧ (r u v ∨ r v u)) : (SimpleGraph.fromRel r).Connected := by
  have key : ∀ v, (SimpleGraph.fromRel r).Reachable 0 v := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      by_cases hv : v = 0
      · rw [hv]
      · obtain ⟨u, huv, hr⟩ := h v hv
        exact (ih u huv).trans (SimpleGraph.Adj.reachable
          ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv.ne, hr⟩))
  exact ⟨fun u v => (key u).symm.trans (key v)⟩

/-- Two edges in opposite directions cancel: the graph of two isolated vertices is
block-decomposable. -/
theorem isBlockDecomposable_isolated : IsBlockDecomposable fun _ _ : Fin 2 => 0 :=
  ⟨2, ![block .I [0, 1], block .I [1, 0]], by unfold IsGluing; decide, by decide,
    connected_fromRel (by decide), by decide⟩

/-- Two edges in the same direction give a double edge. -/
theorem isBlockDecomposable_double :
    IsBlockDecomposable fun u v : Fin 2 => if u < v then 2 else 0 :=
  ⟨2, ![block .I [0, 1], block .I [0, 1]], by unfold IsGluing; decide, by decide,
    connected_fromRel (by decide), by decide⟩

/-- Any orientation of the Dynkin diagram `A₃` is block-decomposable. -/
theorem isBlockDecomposable_A₃ (p q : Bool) : IsBlockDecomposable fun u v : Fin 3 =>
    if (u, v) = (if p then (0, 1) else (1, 0)) ∨ (u, v) = (if q then (1, 2) else (2, 1)) then 1
    else 0 := by
  refine ⟨2, ![block .I (if p then [0, 1] else [1, 0]) (by revert p; decide),
    block .I (if q then [1, 2] else [2, 1]) (by revert q; decide)], ?_, ?_, ?_, ?_⟩
  · unfold IsGluing
    revert p q
    decide
  · revert p q
    decide
  · apply connected_fromRel
    revert p q
    decide
  · revert p q
    decide

/-- The quadrilateral with the edges `0 → 1 → 3` and `0 → 2 → 3`, of type `Ã(2, 2)`, has two block
decompositions: into four edges, and into a block of type IV and the edge which cancels the common
edge of its triangles. -/
theorem isBlockDecomposition_quadrilateral :
    IsBlockDecomposition
        ![block .I [0, 1], block .I [1, 3], block .I [0, 2], block .I [2, 3]]
        !![0, 1, 1, 0; -1, 0, 0, 1; -1, 0, 0, 1; 0, -1, -1, 0] ∧
      IsBlockDecomposition ![block .IV [0, 3, 1, 2], block .I [0, 3]]
        !![0, 1, 1, 0; -1, 0, 0, 1; -1, 0, 0, 1; 0, -1, -1, 0] := by
  refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, ⟨by decide, by decide⟩, ?_⟩ <;>
  · ext u v
    fin_cases u <;> fin_cases v <;> rfl

/-- Three edges with the same source and target are no block decomposition of a triple edge, since
their vertices belong to three blocks. -/
theorem not_isBlockDecomposition_triple :
    ¬ IsBlockDecomposition ![block .I [0, 1], block .I [0, 1], block .I [0, 1]]
      !![0, 3; -3, 0] := by
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd (h 0 1 2 (by decide) (by decide) (by decide)) (by decide)

/-- Four triangles can be glued to an orientation of the edges of an octahedron, in which `u` and
`u + 3` are opposite vertices. -/
theorem isBlockDecomposable_octahedron : ∃ Γ : Fin 6 → Fin 6 → ℕ, IsBlockDecomposable Γ ∧
    ∀ u v, Γ u v + Γ v u = if v = u ∨ v = u + 3 then 0 else 1 := by
  let B : Fin 4 → Block (Fin 6) :=
    ![block .II [0, 1, 2], block .II [0, 4, 5], block .II [3, 1, 5], block .II [3, 4, 2]]
  refine ⟨fun u v => gluedGraph B u v - gluedGraph B v u, ⟨4, B, ?_, ?_, ?_, fun _ _ => rfl⟩, ?_⟩
  · unfold IsGluing
    decide
  · decide
  · exact connected_fromRel (by decide)
  · decide

/-- Between vertices of a block in `V` there are the edges of the block. -/
theorem Block.arrows_vertex (b : Block V) (i j : Fin b.type.card) :
    b.arrows (b.vertex i) (b.vertex j) = b.type.arrows i j := by
  simp [Block.arrows, ite_and]

/-- The edges of a block in `V` join vertices of the block. -/
theorem Block.mem_of_arrows_ne_zero {b : Block V} {u v : V} (h : b.arrows u v ≠ 0) :
    u ∈ b.vertices ∧ v ∈ b.vertices := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  have := (ite_ne_right_iff.mp hj).1
  exact ⟨Block.mem_vertices.mpr ⟨i, this.1⟩, Block.mem_vertices.mpr ⟨j, this.2⟩⟩

/-- A block in `V` is a block with its set of vertices. -/
theorem Block.isBlock (b : Block V) : IsBlock b.type fun u v : b.vertices => b.arrows u v := by
  let f : Fin b.type.card ≃ b.vertices :=
    (Equiv.ofInjective b.vertex b.vertex.injective).trans
      (Equiv.subtypeEquivRight fun v => Block.mem_vertices.symm)
  refine ⟨f.symm, fun u v => ?_⟩
  obtain ⟨i, rfl⟩ := f.surjective u
  obtain ⟨j, rfl⟩ := f.surjective v
  rw [f.symm_apply_apply, f.symm_apply_apply]
  exact b.arrows_vertex i j

theorem Block.arrows_add_arrows_le_one (b : Block V) (u v : V) :
    b.arrows u v + b.arrows v u ≤ 1 := by
  by_cases h : u ∈ b.vertices ∧ v ∈ b.vertices
  · obtain ⟨i, rfl⟩ := Block.mem_vertices.mp h.1
    obtain ⟨j, rfl⟩ := Block.mem_vertices.mp h.2
    rw [b.arrows_vertex, b.arrows_vertex]
    exact b.type.arrows_add_arrows_le_one i j
  · have h1 : b.arrows u v = 0 := by_contra fun h' => h (Block.mem_of_arrows_ne_zero h')
    have h2 : b.arrows v u = 0 := by_contra fun h' => h (Block.mem_of_arrows_ne_zero h').symm
    omega

/-- At most two edges join two vertices of a glued graph. -/
theorem IsGluing.gluedGraph_le_two [Fintype ι] {B : ι → Block V} (hB : IsGluing B) (u v : V) :
    gluedGraph B u v + gluedGraph B v u ≤ 2 := by
  classical
  have h1 : gluedGraph B u v + gluedGraph B v u ≤ #{i | u ∈ (B i).vertices} := by
    rw [gluedGraph, gluedGraph, ← sum_add_distrib, card_filter]
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact (B i).arrows_add_arrows_le_one u v
    · have h1 : (B i).arrows u v = 0 := by_contra fun h' => h (Block.mem_of_arrows_ne_zero h').1
      have h2 : (B i).arrows v u = 0 := by_contra fun h' => h (Block.mem_of_arrows_ne_zero h').2
      omega
  refine h1.trans (not_lt.mp fun h => ?_)
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp h
  have := hB.2 i j k hij hjk hik.symm
  simp only [mem_filter, mem_univ, true_and] at hi hj hk
  exact notMem_empty u (this ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨hi, hj⟩, hk⟩)

/-- A block-decomposable graph has no loops, and two vertices are joined by at most two edges, all
in the same direction. -/
theorem IsBlockDecomposable.multiplicity {Γ : V → V → ℕ} (h : IsBlockDecomposable Γ) (u v : V) :
    Γ u u = 0 ∧ Γ u v ≤ 2 ∧ (Γ u v = 0 ∨ Γ v u = 0) := by
  obtain ⟨n, B, hB, -, -, hΓ⟩ := h
  have := hB.gluedGraph_le_two u v
  simp only [hΓ]
  omega

/-- Three edges between two vertices are not block-decomposable. -/
theorem not_isBlockDecomposable_triple :
    ¬ IsBlockDecomposable fun u v : Fin 2 => if u < v then 3 else 0 :=
  fun h => absurd (h.multiplicity 0 1).2.1 (by decide)

/-- A single vertex is not block-decomposable. -/
theorem not_isBlockDecomposable_vertex : ¬ IsBlockDecomposable fun _ _ : Fin 1 => 0 := by
  rintro ⟨n, B, -, h, -⟩
  obtain ⟨i, -⟩ := h 0
  have h1 := Fintype.card_le_of_embedding (B i).vertex
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  revert h1
  cases (B i).type <;> decide

/-! ### Quivers that need not be connected -/

/-- A single vertex is block-decomposable when single vertices count as blocks. -/
theorem isBlockDecomposableQuiver_vertex :
    IsBlockDecomposableQuiver (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, by decide⟩

/-- A connected quiver with two or more vertices is block-decomposable in the one sense exactly when
it is in the other. -/
theorem isBlockDecomposableQuiver_iff [Nontrivial V] {M : Matrix V V ℤ}
    (hM : Cluster.IsConnectedQuiver M) :
    IsBlockDecomposableQuiver M ↔ ∃ Γ, IsBlockDecomposable Γ ∧ M = arrowMatrix Γ := by
  have key : ∀ a : V → V → ℕ, arrowMatrix (fun u v => a u v - a v u) = arrowMatrix a := fun a => by
    ext u v
    simp only [arrowMatrix, Matrix.of_apply]
    omega
  constructor
  · rintro ⟨n, B, hB, rfl⟩
    have hG : (SimpleGraph.fromRel fun u v => gluedGraph B u v ≠ 0).Connected := by
      refine SimpleGraph.Connected.mono (fun u v h => ?_) hM
      rw [SimpleGraph.fromRel_adj] at h ⊢
      refine ⟨h.1, ?_⟩
      simp only [arrowMatrix, Matrix.of_apply] at h
      omega
    refine ⟨_, ⟨n, B, hB, fun v => ?_, hG, fun _ _ => rfl⟩, (key _).symm⟩
    obtain ⟨u, hu⟩ := exists_ne v
    obtain ⟨p⟩ := hG.preconnected v u
    cases p with
    | nil => exact absurd rfl hu
    | cons h _ =>
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
      · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
        exact ⟨i, (Block.mem_of_arrows_ne_zero hi).1⟩
      · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
        exact ⟨i, (Block.mem_of_arrows_ne_zero hi).2⟩
  · rintro ⟨Γ, ⟨n, B, hB, -, -, hΓ⟩, rfl⟩
    refine ⟨n, B, hB, ?_⟩
    rw [← key (gluedGraph B)]
    congr 1
    ext u v
    exact hΓ u v

/-- The block `b`, moved along the injection `f`. -/
def Block.map {W : Type*} (f : V ↪ W) (b : Block V) : Block W :=
  ⟨b.type, b.vertex.trans f⟩

omit [DecidableEq V] in
theorem Block.map_vertices {W : Type*} (f : V ↪ W) (b : Block V) :
    (b.map f).vertices = b.vertices.map f := (map_map _ _ _).symm

omit [DecidableEq V] in
theorem Block.map_outlets {W : Type*} (f : V ↪ W) (b : Block V) :
    (b.map f).outlets = b.outlets.map f := (map_map _ _ _).symm

theorem Block.map_arrows {W : Type*} [DecidableEq W] (f : V ↪ W) (b : Block V) (u v : V) :
    (b.map f).arrows (f u) (f v) = b.arrows u v := by
  change (∑ i, ∑ j,
    if f (b.vertex i) = f u ∧ f (b.vertex j) = f v then b.type.arrows i j else 0) = _
  simp only [f.injective.eq_iff]
  rfl

omit [DecidableEq V] in
theorem Block.map_arrows_eq_zero {W : Type*} [DecidableEq W] (f : V ↪ W) (b : Block V) {u v : W}
    (h : (∀ x, f x ≠ u) ∨ ∀ x, f x ≠ v) : (b.map f).arrows u v = 0 := by
  by_contra h'
  have := Block.mem_of_arrows_ne_zero h'
  simp only [Block.map_vertices, mem_map] at this
  obtain ⟨⟨x, -, hx⟩, y, -, hy⟩ := this
  exact h.elim (fun h => h x hx) fun h => h y hy

/-- A disjoint union of block-decomposable quivers is block-decomposable. -/
theorem IsBlockDecomposableQuiver.fromBlocks {W : Type*} [DecidableEq W] {M : Matrix V V ℤ}
    {N : Matrix W W ℤ} (hM : IsBlockDecomposableQuiver M) (hN : IsBlockDecomposableQuiver N) :
    IsBlockDecomposableQuiver (Matrix.fromBlocks M 0 0 N) := by
  obtain ⟨m, B, ⟨hB1, hB2⟩, rfl⟩ := hM
  obtain ⟨n, C, ⟨hC1, hC2⟩, rfl⟩ := hN
  let D : Fin m ⊕ Fin n → Block (V ⊕ W) :=
    Sum.elim (fun i => (B i).map .inl) fun i => (C i).map .inr
  have hBC : ∀ i j, ((B i).map .inl : Block (V ⊕ W)).vertices ∩ ((C j).map .inr).vertices = ∅ :=
    fun i j => by
      rw [Block.map_vertices, Block.map_vertices]
      exact disjoint_iff_inter_eq_empty.mp (disjoint_map_inl_map_inr _ _)
  have hCB : ∀ i j, ((C i).map .inr : Block (V ⊕ W)).vertices ∩ ((B j).map .inl).vertices = ∅ :=
    fun i j => by rw [inter_comm, hBC]
  have hD : IsGluing D := by
    constructor
    · rintro (i | i) (j | j) hij
      · simpa [D, Block.map_vertices, Block.map_outlets, ← map_inter] using
          hB1 i j (by simpa using hij)
      · simp [D, hBC]
      · simp [D, hCB]
      · simpa [D, Block.map_vertices, Block.map_outlets, ← map_inter] using
          hC1 i j (by simpa using hij)
    · rintro (i | i) (j | j) (k | k) hij hjk hki
      · simpa [D, Block.map_vertices, ← map_inter] using
          hB2 i j k (by simpa using hij) (by simpa using hjk) (by simpa using hki)
      · simp [D, inter_assoc, hBC]
      · simp [D, hBC]
      · simp [D, hBC]
      · simp [D, hCB]
      · simp [D, hCB]
      · simp [D, inter_assoc, hCB]
      · simpa [D, Block.map_vertices, ← map_inter] using
          hC2 i j k (by simpa using hij) (by simpa using hjk) (by simpa using hki)
  have he := (finSumFinEquiv (m := m) (n := n)).symm.injective
  refine ⟨m + n, D ∘ finSumFinEquiv.symm, ⟨fun i j hij => hD.1 _ _ (he.ne hij),
    fun i j k hij hjk hki => hD.2 _ _ _ (he.ne hij) (he.ne hjk) (he.ne hki)⟩, ?_⟩
  have hG : ∀ u v, gluedGraph (D ∘ finSumFinEquiv.symm) u v =
      ∑ i, ((B i).map .inl).arrows u v + ∑ i, ((C i).map .inr).arrows u v := fun u v =>
    (Fintype.sum_equiv finSumFinEquiv.symm _ (fun i => (D i).arrows u v) fun _ => rfl).trans
      (Fintype.sum_sum_type _)
  have hl : ∀ u v, (∀ x, .inl x ≠ u) ∨ (∀ x, .inl x ≠ v) →
      ∑ i, ((B i).map .inl : Block (V ⊕ W)).arrows u v = 0 := fun u v h =>
    sum_eq_zero fun i _ => Block.map_arrows_eq_zero .inl (B i) h
  have hr : ∀ u v, (∀ x, .inr x ≠ u) ∨ (∀ x, .inr x ≠ v) →
      ∑ i, ((C i).map .inr : Block (V ⊕ W)).arrows u v = 0 := fun u v h =>
    sum_eq_zero fun i _ => Block.map_arrows_eq_zero .inr (C i) h
  have hB : ∀ u v, gluedGraph (D ∘ finSumFinEquiv.symm) (.inl u) (.inl v) = gluedGraph B u v :=
    fun u v => by
      rw [hG, hr _ _ (Or.inl fun _ => Sum.inr_ne_inl), add_zero]
      exact sum_congr rfl fun i _ => (B i).map_arrows .inl u v
  have hC : ∀ u v, gluedGraph (D ∘ finSumFinEquiv.symm) (.inr u) (.inr v) = gluedGraph C u v :=
    fun u v => by
      rw [hG, hl _ _ (Or.inl fun _ => Sum.inl_ne_inr), zero_add]
      exact sum_congr rfl fun i _ => (C i).map_arrows .inr u v
  have h0 : ∀ u v, gluedGraph (D ∘ finSumFinEquiv.symm) (.inl u) (.inr v) = 0 := fun u v => by
    rw [hG, hl _ _ (Or.inr fun _ => Sum.inl_ne_inr), hr _ _ (Or.inl fun _ => Sum.inr_ne_inl)]
  have h0' : ∀ u v, gluedGraph (D ∘ finSumFinEquiv.symm) (.inr u) (.inl v) = 0 := fun u v => by
    rw [hG, hl _ _ (Or.inl fun _ => Sum.inl_ne_inr), hr _ _ (Or.inr fun _ => Sum.inr_ne_inl)]
  ext (u | u) (v | v) <;> simp [arrowMatrix, hB, hC, h0, h0']

end Published3.Cluster
