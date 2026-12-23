import Canon.Topology.Knot.FiniteType.ChordDiagram.Tree


noncomputable section

namespace JacobiDiagram

open HalfEdge

variable {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]

def innerVertex : HalfEdge X Y → ℕ
  | .inner v _ => v
  | _ => 0

def centers (D : JacobiDiagram X Y) : Finset ℕ :=
  (D.ends.filter (·.isInner)).image innerVertex

def subdivisionNodes (D : JacobiDiagram X Y) : Finset (HalfEdge X Y ⊕ ℕ) :=
  D.ends.disjSum D.centers

def SubdivisionAdj (D : JacobiDiagram X Y) : HalfEdge X Y ⊕ ℕ → HalfEdge X Y ⊕ ℕ → Prop
  | .inl a, .inl b => b = D.pair a ∧ a ≠ b
  | .inl a, .inr w => ∃ k, a = .inner w k
  | .inr v, .inl b => ∃ k, b = .inner v k
  | .inr _, .inr _ => False

def subdivision (D : JacobiDiagram X Y) : SimpleGraph D.subdivisionNodes where
  Adj x y := D.SubdivisionAdj x.1 y.1
  symm := ⟨by
    rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ h
    · obtain ⟨rfl, hne⟩ := h
      exact ⟨(D.pair_pair x).symm, Ne.symm hne⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro ⟨x | x, hx⟩ h
    · exact h.2 rfl
    · exact h⟩

def IsPrintedTree (D : JacobiDiagram X Y) : Prop :=
  D.subdivision.IsTree

theorem pair_mem_ends (D : JacobiDiagram X Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra hn
  exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he

omit [DecidableEq Y] in
theorem pair_ne_self (D : JacobiDiagram X Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ≠ e :=
  fun h => (D.pair_eq_self e).1 h he

omit [DecidableEq Y] in
theorem mem_centers (D : JacobiDiagram X Y) (v : ℕ) (k : Fin 3) :
    v ∈ D.centers ↔ HalfEdge.inner v k ∈ D.ends := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
    rw [Finset.mem_filter] at he
    rcases e with ⟨w, l⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · exact D.inner_mem w l k he.1
    · exact absurd he.2 Bool.false_ne_true
    · exact absurd he.2 Bool.false_ne_true
  · intro h
    exact Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

theorem card_inner_eq (D : JacobiDiagram X Y) :
    (D.ends.filter (·.isInner)).card = 3 * D.centers.card := by
  have : D.ends.filter (·.isInner) =
      (D.centers ×ˢ (Finset.univ : Finset (Fin 3))).image fun p => HalfEdge.inner p.1 p.2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_true, Prod.exists]
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · simp only [HalfEdge.isInner, and_true, HalfEdge.inner.injEq]
      constructor
      · intro h
        exact ⟨v, k, (D.mem_centers v k).2 h, rfl, rfl⟩
      · rintro ⟨w, l, hw, rfl, rfl⟩
        exact (D.mem_centers w l).1 hw
    · simp only [HalfEdge.isInner, Bool.false_eq_true, and_false, reduceCtorEq, exists_false]
    · simp only [HalfEdge.isInner, Bool.false_eq_true, and_false, reduceCtorEq, exists_false]
  rw [this, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, mul_comm]
  rintro ⟨v, k⟩ ⟨w, l⟩ h
  simp only [HalfEdge.inner.injEq] at h
  rw [h.1, h.2]

def TreeStep (D : JacobiDiagram X Y) (a b : HalfEdge X Y) : Prop :=
  b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k'

def nodeEnd : HalfEdge X Y ⊕ ℕ → HalfEdge X Y
  | .inl a => a
  | .inr v => .inner v 0

theorem reachable_of_treeStep (D : JacobiDiagram X Y) {a b : HalfEdge X Y} (ha : a ∈ D.ends)
    (h : Relation.ReflTransGen D.TreeStep a b) :
    ∃ hb : b ∈ D.ends, D.subdivision.Reachable ⟨.inl a, Finset.inl_mem_disjSum.2 ha⟩
      ⟨.inl b, Finset.inl_mem_disjSum.2 hb⟩ := by
  induction h with
  | refl => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hr⟩ := ih
    rename_i b c _
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · refine ⟨D.pair_mem_ends hb, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
      exact ⟨rfl, (D.pair_ne_self hb).symm⟩
    · have hv : v ∈ D.centers := (D.mem_centers v k).2 hb
      have hk' : HalfEdge.inner v k' ∈ D.ends := (D.mem_centers v k').1 hv
      refine ⟨hk', hr.trans ?_⟩
      have h1 : D.subdivision.Adj ⟨.inl (.inner v k), Finset.inl_mem_disjSum.2 hb⟩
          ⟨.inr v, Finset.inr_mem_disjSum.2 hv⟩ := ⟨k, rfl⟩
      have h2 : D.subdivision.Adj ⟨.inr v, Finset.inr_mem_disjSum.2 hv⟩
          ⟨.inl (.inner v k'), Finset.inl_mem_disjSum.2 hk'⟩ := ⟨k', rfl⟩
      exact h1.reachable.trans h2.reachable

omit [DecidableEq Y] in
theorem treeStep_of_adj (D : JacobiDiagram X Y) {x y : D.subdivisionNodes}
    (h : D.subdivision.Adj x y) :
    Relation.ReflTransGen D.TreeStep (nodeEnd x.1) (nodeEnd y.1) := by
  obtain ⟨x | x, hx⟩ := x <;> obtain ⟨y | y, hy⟩ := y
  · exact .single (Or.inl h.1)
  · obtain ⟨k, rfl⟩ := h
    exact .single (Or.inr ⟨y, k, 0, rfl, rfl⟩)
  · obtain ⟨k, rfl⟩ := h
    exact .single (Or.inr ⟨x, 0, k, rfl, rfl⟩)
  · exact h.elim

theorem subdivision_connected_iff (D : JacobiDiagram X Y) :
    D.subdivision.Connected ↔ D.ends.Nonempty ∧
      ∀ e ∈ D.ends, ∀ e' ∈ D.ends, Relation.ReflTransGen D.TreeStep e e' := by
  constructor
  · intro hc
    refine ⟨?_, fun e he e' he' => ?_⟩
    · obtain ⟨⟨x | v, hx⟩⟩ := hc.nonempty
      · exact ⟨x, Finset.inl_mem_disjSum.1 hx⟩
      · exact ⟨_, (D.mem_centers v 0).1 (Finset.inr_mem_disjSum.1 hx)⟩
    · have hr := hc.preconnected ⟨.inl e, Finset.inl_mem_disjSum.2 he⟩
        ⟨.inl e', Finset.inl_mem_disjSum.2 he'⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      exact Relation.ReflTransGen.lift' (fun x : D.subdivisionNodes => nodeEnd x.1)
        (fun _ _ h => D.treeStep_of_adj h) _ _ hr
  · rintro ⟨⟨e₀, he₀⟩, hconn⟩
    have hbase : ∀ x : D.subdivisionNodes,
        D.subdivision.Reachable x ⟨.inl e₀, Finset.inl_mem_disjSum.2 he₀⟩ := by
      rintro ⟨x | v, hx⟩
      · have ha := Finset.inl_mem_disjSum.1 hx
        exact (D.reachable_of_treeStep ha (hconn x ha e₀ he₀)).2
      · have hv := Finset.inr_mem_disjSum.1 hx
        have h0 := (D.mem_centers v 0).1 hv
        have h1 : D.subdivision.Adj ⟨.inr v, hx⟩ ⟨.inl (.inner v 0),
            Finset.inl_mem_disjSum.2 h0⟩ := ⟨0, rfl⟩
        exact h1.reachable.trans (D.reachable_of_treeStep h0 (hconn _ h0 e₀ he₀)).2
    have : Nonempty D.subdivisionNodes := ⟨⟨.inl e₀, Finset.inl_mem_disjSum.2 he₀⟩⟩
    exact SimpleGraph.Connected.mk fun x y => (hbase x).trans (hbase y).symm

open Classical in
theorem card_filter_adj_inl (D : JacobiDiagram X Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    (D.subdivisionNodes.filter (D.SubdivisionAdj (.inl e))).card =
      if e.isInner then 2 else 1 := by
  have huni : e.isInner = false →
      (D.subdivisionNodes.filter (D.SubdivisionAdj (.inl e))).card = 1 := by
    intro hi
    have : D.subdivisionNodes.filter (D.SubdivisionAdj (Sum.inl e)) =
        {(Sum.inl (D.pair e) : HalfEdge X Y ⊕ ℕ)} := by
      ext x
      rcases x with b | w
      · simp only [Finset.mem_filter, subdivisionNodes, Finset.inl_mem_disjSum, SubdivisionAdj,
          Finset.mem_singleton, Sum.inl.injEq]
        constructor
        · exact fun h => h.2.1
        · rintro rfl
          exact ⟨D.pair_mem_ends he, rfl, (D.pair_ne_self he).symm⟩
      · simp only [Finset.mem_filter, subdivisionNodes, Finset.inr_mem_disjSum, SubdivisionAdj,
          Finset.mem_singleton, reduceCtorEq, iff_false, not_and]
        rintro - ⟨k, rfl⟩
        simp [HalfEdge.isInner] at hi
    rw [this, Finset.card_singleton]
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · have hv : v ∈ D.centers := (D.mem_centers v k).2 he
    have : D.subdivisionNodes.filter (D.SubdivisionAdj (.inl (.inner v k))) =
        {(Sum.inl (D.pair (.inner v k)) : HalfEdge X Y ⊕ ℕ), Sum.inr v} := by
      ext x
      rcases x with b | w
      · simp only [Finset.mem_filter, subdivisionNodes, Finset.inl_mem_disjSum, SubdivisionAdj,
          Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
        constructor
        · exact fun h => h.2.1
        · rintro rfl
          exact ⟨D.pair_mem_ends he, rfl, (D.pair_ne_self he).symm⟩
      · simp only [Finset.mem_filter, subdivisionNodes, Finset.inr_mem_disjSum, SubdivisionAdj,
          Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · rintro ⟨-, k', h⟩
          exact (HalfEdge.inner.inj h).1.symm
        · rintro rfl
          exact ⟨hv, k, rfl⟩
    rw [this, Finset.card_pair (by simp)]
    rfl
  all_goals
    rw [huni rfl]
    rfl

open Classical in
theorem card_filter_adj_inr (D : JacobiDiagram X Y) {v : ℕ} (hv : v ∈ D.centers) :
    (D.subdivisionNodes.filter (D.SubdivisionAdj (.inr v))).card = 3 := by
  have : D.subdivisionNodes.filter (D.SubdivisionAdj (.inr v)) =
      {(Sum.inl (.inner v 0) : HalfEdge X Y ⊕ ℕ), Sum.inl (.inner v 1),
        Sum.inl (.inner v 2)} := by
    ext x
    rcases x with b | w
    · simp only [Finset.mem_filter, subdivisionNodes, Finset.inl_mem_disjSum, SubdivisionAdj,
        Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
      constructor
      · rintro ⟨-, k, rfl⟩
        fin_cases k <;> simp
      · intro h
        have hk : ∃ k : Fin 3, b = .inner v k := by
          rcases h with rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
        obtain ⟨k, rfl⟩ := hk
        exact ⟨(D.mem_centers v k).1 hv, k, rfl⟩
    · simp only [Finset.mem_filter, subdivisionNodes, Finset.inr_mem_disjSum, SubdivisionAdj,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, and_false, or_self]
  rw [this]
  simp

theorem two_mul_card_edgeSet (D : JacobiDiagram X Y) :
    2 * Nat.card D.subdivision.edgeSet = 2 * (D.ends.filter (·.isInner)).card +
      (D.ends.filter (!·.isInner)).card + 3 * D.centers.card := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ x : D.subdivisionNodes, D.subdivision.degree x =
      (D.subdivisionNodes.filter (D.SubdivisionAdj x.1)).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨y, hy⟩, h, rfl⟩
  simp only [hdeg]
  rw [Finset.sum_coe_sort D.subdivisionNodes
    (fun x => (D.subdivisionNodes.filter (D.SubdivisionAdj x)).card)]
  have hsum := Finset.sum_disjSum D.ends D.centers
    (fun x => (D.subdivisionNodes.filter (D.SubdivisionAdj x)).card)
  rw [show D.ends.disjSum D.centers = D.subdivisionNodes from rfl] at hsum
  rw [hsum, Finset.sum_congr rfl fun e he => D.card_filter_adj_inl he,
    Finset.sum_congr rfl fun v hv => D.card_filter_adj_inr hv, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Finset.filter_congr (p := fun e : HalfEdge X Y => ¬ e.isInner = true)
      (q := fun e : HalfEdge X Y => (!e.isInner) = true) (fun e _ => by simp)]
  ring

omit [DecidableEq Y] in
theorem card_subdivisionNodes (D : JacobiDiagram X Y) :
    Nat.card D.subdivisionNodes = (D.ends.filter (·.isInner)).card +
      (D.ends.filter (!·.isInner)).card + D.centers.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, subdivisionNodes, Finset.card_disjSum,
    ← Finset.card_filter_add_card_filter_not (s := D.ends)
      (fun e : HalfEdge X Y => e.isInner = true),
    Finset.filter_congr (p := fun e : HalfEdge X Y => ¬ e.isInner = true)
      (q := fun e : HalfEdge X Y => (!e.isInner) = true) (fun e _ => by simp)]

theorem isTree_iff_isPrintedTree (D : JacobiDiagram X Y) : D.IsTree ↔ D.IsPrintedTree := by
  rw [IsPrintedTree, SimpleGraph.isTree_iff_connected_and_card, subdivision_connected_iff, IsTree]
  have h2 := D.two_mul_card_edgeSet
  have h3 := D.card_inner_eq
  have hN := D.card_subdivisionNodes
  constructor
  · rintro ⟨hc, hcount⟩
    have hne : (D.ends.filter (!·.isInner)).Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨⟨hne.mono (Finset.filter_subset _ _), hc⟩, by omega⟩
  · rintro ⟨⟨-, hc⟩, hcard⟩
    exact ⟨hc, by omega⟩

theorem isTree_iff_nonempty_connected_isAcyclic (D : JacobiDiagram X Y) :
    D.IsTree ↔ D.ends.Nonempty ∧ D.subdivision.Connected ∧ D.subdivision.IsAcyclic := by
  rw [isTree_iff_isPrintedTree, IsPrintedTree, SimpleGraph.isTree_iff]
  constructor
  · rintro ⟨hc, ha⟩
    exact ⟨((D.subdivision_connected_iff).1 hc).1, hc, ha⟩
  · rintro ⟨-, hc, ha⟩
    exact ⟨hc, ha⟩

theorem count_iff_isAcyclic_of_connected (D : JacobiDiagram X Y) (hc : D.subdivision.Connected) :
    (D.ends.filter (!·.isInner)).card = (D.ends.filter (·.isInner)).card / 3 + 2 ↔
      D.subdivision.IsAcyclic := by
  have h := D.isTree_iff_isPrintedTree
  rw [IsPrintedTree, SimpleGraph.isTree_iff] at h
  have hconn := (D.subdivision_connected_iff).1 hc
  constructor
  · intro hcount
    exact (h.1 (by unfold IsTree; exact ⟨hconn.2, hcount⟩)).2
  · intro ha
    have ht := h.2 ⟨hc, ha⟩
    unfold IsTree at ht
    exact ht.2

theorem mem_pointTrees_iff {m : ℕ} (D : JacobiDiagram (.twist 0) (Fin m)) :
    D ∈ pointTrees m ↔ D.IsOnPoints ∧ D.IsPrintedTree := by
  show D.IsOnPoints ∧ D.IsTree ↔ _
  rw [isTree_iff_isPrintedTree]

theorem caterpillar_inner_reach {n : ℕ} (f : Fin (n + 2) → Y) (v : ℕ) (hv : v < n) (k : Fin 3) :
    Relation.ReflTransGen (fun a b => b = (caterpillar (X := X) f).pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') (.inner v k) (.leg (f 0) 0) := by
  induction v generalizing k with
  | zero =>
    refine .head (Or.inr ⟨0, k, 0, rfl, rfl⟩) (.single (Or.inl ?_))
    simp [caterpillar, caterpillarPair, hv]
  | succ v ih =>
    refine .head (Or.inr ⟨v + 1, k, 0, rfl, rfl⟩) (.head (Or.inl ?_) (ih (by omega) 2))
    simp [caterpillar, caterpillarPair, hv]

theorem caterpillar_reach {n : ℕ} (f : Fin (n + 2) → Y) (e : HalfEdge X Y)
    (he : e ∈ (caterpillar (X := X) f).ends) :
    Relation.ReflTransGen (fun a b => b = (caterpillar (X := X) f).pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') e (.leg (f 0) 0) := by
  simp only [caterpillar, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_univ, and_true] at he
  rcases he with ⟨⟨v, k⟩, hv, rfl⟩ | ⟨p, -, rfl⟩
  · exact caterpillar_inner_reach f v hv k
  · by_cases h0 : p.1 = 0
    · obtain rfl : p = 0 := Fin.ext h0
      exact .refl
    · by_cases h1 : p.1 = n + 1
      · by_cases hn : n = 0
        · subst hn
          refine .single (Or.inl ?_)
          obtain rfl : p = 1 := Fin.ext h1
          simp [caterpillar, caterpillarPair]
        · obtain rfl : p = Fin.last (n + 1) := Fin.ext h1
          refine .head (Or.inl ?_) (caterpillar_inner_reach f (n - 1) (by omega) 2)
          simp [caterpillar, caterpillarPair, hn, Fin.last]
      · refine .head (Or.inl ?_) (caterpillar_inner_reach f (p.1 - 1) (by omega) 1)
        simp [caterpillar, caterpillarPair, h0, h1]

theorem caterpillar_isTree {n : ℕ} (f : Fin (n + 2) → Y) : (caterpillar (X := X) f).IsTree := by
  have hsymm : ∀ {a b : HalfEdge X Y}, Relation.ReflTransGen
      (fun a b => b = (caterpillar (X := X) f).pair a ∨ ∃ v k k', a = .inner v k ∧
        b = .inner v k') a b →
      Relation.ReflTransGen (fun a b => b = (caterpillar (X := X) f).pair a ∨
        ∃ v k k', a = .inner v k ∧ b = .inner v k') b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      refine .head ?_ ih
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · exact .inl ((caterpillar f).pair_pair _).symm
      · exact .inr ⟨v, k', k, rfl, rfl⟩
  refine ⟨fun e he e' he' => (caterpillar_reach f e he).trans (hsymm (caterpillar_reach f e' he')),
    ?_⟩
  have hi : (caterpillar (X := X) f).ends.filter (·.isInner) =
      (Finset.range n ×ˢ Finset.univ).image (fun x : ℕ × Fin 3 => HalfEdge.inner x.1 x.2) := by
    ext e
    simp only [caterpillar, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | ⟨p, -, rfl⟩, hi⟩
      · exact h
      · simp [HalfEdge.isInner] at hi
    · rintro ⟨x, hx, rfl⟩
      exact ⟨.inl ⟨x, hx, rfl⟩, rfl⟩
  have hl : (caterpillar (X := X) f).ends.filter (!·.isInner) =
      Finset.univ.image fun p : Fin (n + 2) => HalfEdge.leg (X := X) (f p) p.1 := by
    ext e
    simp only [caterpillar, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, -, rfl⟩ | h, hi⟩
      · simp [HalfEdge.isInner] at hi
      · exact h
    · rintro ⟨p, hp, rfl⟩
      exact ⟨.inr ⟨p, hp, rfl⟩, rfl⟩
  rw [hi, hl, Finset.card_image_of_injective, Finset.card_image_of_injective]
  · simp
  · rintro ⟨v, k⟩ ⟨w, l⟩ h
    obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj h
    rfl
  · intro p q h
    exact Fin.ext (HalfEdge.leg.inj h).2

theorem treeLabels_injective {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Function.Injective (treeLabels τ) := by
  intro p q h
  have hp := p.2
  have hq := q.2
  unfold treeLabels at h
  split_ifs at h with h1 h2 h2
  · exact h
  · have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    have := (τ ⟨q.1 - 1, by omega⟩).2
    omega
  · have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    have := (τ ⟨p.1 - 1, by omega⟩).2
    omega
  · have h' := τ.injective (Fin.castSucc_injective _ (Fin.succ_injective _ h))
    have := congrArg Fin.val h'
    simp only at this
    exact Fin.ext (by omega)

theorem basisT_isOnPoints {k : ℕ} (τ : Equiv.Perm (Fin k)) : (basisT τ).IsOnPoints := by
  intro i
  obtain ⟨p, rfl⟩ := (Finite.injective_iff_surjective.1 (treeLabels_injective τ)) i
  have hmem : ∀ n, HalfEdge.leg (treeLabels τ p) n ∈ (basisT τ).ends ↔ n = p.1 := by
    intro n
    simp only [basisT, caterpillar, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, true_and, reduceCtorEq, and_false, exists_false,
      false_or, HalfEdge.leg.injEq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [treeLabels_injective τ hq]
    · rintro rfl
      exact ⟨p, rfl, rfl⟩
  exact ⟨p.1, (hmem _).2 rfl, fun n hn => (hmem n).1 hn⟩

end JacobiDiagram

open JacobiDiagram

namespace JacobiSpace

def printedTreePart (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (JacobiSpace R (.twist 0) (Fin m)) :=
  Submodule.span R ((fun D => Submodule.Quotient.mk (Finsupp.single D 1)) ''
    {D : JacobiDiagram (.twist 0) (Fin m) | D.IsOnPoints ∧ D.IsPrintedTree})

theorem treePart_eq_printedTreePart (R : Type*) [CommRing R] (m : ℕ) :
    treePart R m = printedTreePart R m := by
  rw [treePart, printedTreePart]
  congr 2
  ext D
  exact mem_pointTrees_iff D

theorem circleTree_mem_treePart (R : Type*) [Field R] [CharZero R] (k : ℕ) :
    circleTree R k ∈ treePart R (k + 2) :=
  Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨basisT τ, ⟨basisT_isOnPoints τ, caterpillar_isTree _⟩, rfl⟩)

end JacobiSpace
