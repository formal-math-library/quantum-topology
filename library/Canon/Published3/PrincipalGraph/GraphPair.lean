import Canon.Published3.PrincipalGraph.DualData
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.GetD

/-!
# Extensions and translations of graph pairs

A classification of principal graphs looks for all graph pairs which begin like a given finite one,
with an even number of further edges put in front.

## Main definitions

* `Published3.GraphPair.translate`: the translation of a graph pair by an even number.
* `Published3.GraphPair.IsExtension`: one graph pair goes on where another one stops.
* `Published3.GraphPair.IsTranslatedExtension`: the family of graph pairs that belongs to a weed.
* `Published3.FiniteGraphPair`: the data of a picture of a finite graph pair, depth by depth.
* `Published3.FiniteGraphPair.toGraphPair`: the graph pair with these data.
-/

namespace Published3

universe u v

namespace GraphPair

variable {V : Bool → Type u} {W : Bool → Type v}

/-- The **translation by `2 * t`** of a graph pair: a path of `2 * t` edges is put in front of each
of the two base vertices, and its first vertex is the new base vertex. Along the new paths the
vertices of even depth are self-dual and those of odd depth are dual to each other.

See more: amp-classification-subfactors-index p.8 -/
def translate (Γ : GraphPair V) (t : ℕ) : GraphPair fun s => Fin (2 * t) ⊕ V s where
  graph s :=
    { adj := fun
        | .inl i, .inl j => if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
        | .inl i, .inr v | .inr v, .inl i => if i.1 + 1 = 2 * t ∧ Γ.depth s v = 0 then 1 else 0
        | .inr v, .inr w => (Γ.graph s).adj v w
      adj_comm := by
        rintro (i | v) (j | w)
        · simp only [or_comm]
        · rfl
        · rfl
        · exact (Γ.graph s).adj_comm v w
      base := if h : 0 < 2 * t then .inl ⟨0, h⟩ else .inr (Γ.graph s).base }
  depth s
    | .inl i => i
    | .inr v => 2 * t + Γ.depth s v
  dual
    | ⟨s, .inl i⟩ => ⟨if Even i.1 then s else !s, .inl i⟩
    | ⟨s, .inr v⟩ => ⟨(Γ.dual ⟨s, v⟩).1, .inr (Γ.dual ⟨s, v⟩).2⟩
  depth_eq_zero s v := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rcases v with i | v
      · exact absurd i.2 (by simp)
      · simp [Γ.depth_eq_zero]
    · have h : 0 < 2 * t := by omega
      rcases v with i | v
      · simp [h, Fin.ext_iff]
      · simp [h, ht.ne']
  depth_adj s v w h := by
    rcases v with i | v <;> rcases w with j | w
    · have := (ite_ne_right_iff.mp h).1
      change i.1 = j.1 + 1 ∨ j.1 = i.1 + 1
      omega
    · have := (ite_ne_right_iff.mp h).1
      change i.1 = 2 * t + Γ.depth s w + 1 ∨ 2 * t + Γ.depth s w = i.1 + 1
      omega
    · have := (ite_ne_right_iff.mp h).1
      change 2 * t + Γ.depth s v = j.1 + 1 ∨ j.1 = 2 * t + Γ.depth s v + 1
      omega
    · have := Γ.depth_adj s v w h
      change 2 * t + Γ.depth s v = 2 * t + Γ.depth s w + 1 ∨
        2 * t + Γ.depth s w = 2 * t + Γ.depth s v + 1
      omega
  exists_lower s v h := by
    rcases v with i | v
    · obtain ⟨i, hi⟩ := i
      cases i with
      | zero => exact absurd rfl h
      | succ i => exact ⟨.inl ⟨i, by omega⟩, ite_ne_right_iff.mpr ⟨.inr rfl, one_ne_zero⟩, rfl⟩
    · by_cases hv : Γ.depth s v = 0
      · have ht : 0 < 2 * t := by
          refine Nat.pos_of_ne_zero fun h0 => h ?_
          change 2 * t + Γ.depth s v = 0
          omega
        refine ⟨.inl ⟨2 * t - 1, by omega⟩,
          ite_ne_right_iff.mpr ⟨⟨?_, hv⟩, Nat.succ_ne_zero _⟩, ?_⟩
        · change 2 * t - 1 + 1 = 2 * t
          omega
        · change 2 * t + Γ.depth s v = 2 * t - 1 + 1
          omega
      · obtain ⟨w, hw, hd⟩ := Γ.exists_lower s v hv
        exact ⟨.inr w, hw, by
          change 2 * t + Γ.depth s v = 2 * t + Γ.depth s w + 1
          omega⟩
  dual_dual x := by
    obtain ⟨s, i | v⟩ := x
    · refine congrArg (fun b : Bool => (⟨b, .inl i⟩ : Σ s, Fin (2 * t) ⊕ V s)) ?_
      by_cases hi : Even i.1 <;> simp [hi]
    · exact congrArg (fun y : Σ s, V s => (⟨y.1, .inr y.2⟩ : Σ s, Fin (2 * t) ⊕ V s))
        (Γ.dual_dual ⟨s, v⟩)
  depth_dual x := by
    obtain ⟨s, i | v⟩ := x
    · rfl
    · exact congrArg (2 * t + ·) (Γ.depth_dual ⟨s, v⟩)
  dual_fst x := by
    obtain ⟨s, i | v⟩ := x
    · by_cases hi : Even i.1 <;> simp [hi]
    · refine (Γ.dual_fst ⟨s, v⟩).trans ?_
      change _ ↔ Even (2 * t + Γ.depth s v)
      simp [Nat.even_add]

/-- The graph pair `Γ'` is an **extension** of the graph pair `Γ`: for some depth `k`, deleting the
vertices of `Γ'` above depth `k` leaves a copy of `Γ`, with the same depths, edges and duals.

See more: amp-classification-subfactors-index p.8
Convention: a graph pair counts as an extension of itself. -/
def IsExtension (Γ : GraphPair V) (Γ' : GraphPair W) : Prop :=
  ∃ (k : ℕ) (f : (s : Bool) → V s → W s),
    (∀ s, (f s).Injective ∧ Set.range (f s) = {w | Γ'.depth s w ≤ k}) ∧
    (∀ s v, Γ'.depth s (f s v) = Γ.depth s v) ∧
    (∀ s v w, (Γ'.graph s).adj (f s v) (f s w) = (Γ.graph s).adj v w) ∧
    ∀ x, Γ'.dual (Sigma.map id f x) = Sigma.map id f (Γ.dual x)

/-- The graph pair `Γ'` is a **translated extension** of `Γ`: it is an extension of the translation
of `Γ` by some even number. When `Γ` is finite these are the graph pairs of the *weed* `Γ`.

See more: amp-classification-subfactors-index p.8 -/
def IsTranslatedExtension (Γ : GraphPair V) (Γ' : GraphPair W) : Prop :=
  ∃ t, (Γ.translate t).IsExtension Γ'

end GraphPair

/-- The number of vertices of depth `k` of a graph with the given rows. -/
def FiniteGraphPair.levelSize (rows : List (List (List ℕ))) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (rows.getD k []).length

/-- A **finite graph pair** with its dual data, written out depth by depth for `Γ₊`, that is `true`,
and for `Γ₋`, that is `false`. The vertices of each depth stand in an order, and the vertices of an
odd depth of `Γ₊` are dual to those of `Γ₋` in this order.

See more: amp-classification-subfactors-index p.7
See more: amp-classification-subfactors-index p.8 -/
structure FiniteGraphPair where
  /-- The vertices of the depths `1, 2, 3, …`; each is given by its numbers of edges to the
  vertices one depth lower. -/
  rows : Bool → List (List (List ℕ))
  /-- The duals of the vertices of the depths `0, 2, 4, …`, given by their places in the order of
  that depth, counted from one. -/
  duals : Bool → List (List ℕ)
  /-- A row has an entry for each vertex one depth lower, and some entry is not zero. -/
  row_ne_zero : ∀ s, ∀ k < (rows s).length, ∀ row ∈ (rows s).getD k [],
    row.length = FiniteGraphPair.levelSize (rows s) k ∧ ∃ n ∈ row, n ≠ 0 := by decide
  /-- The two graphs have the same number of vertices in each odd depth. -/
  levelSize_odd : ∀ k ≤ (rows true).length + (rows false).length, ¬ Even k →
    FiniteGraphPair.levelSize (rows true) k = FiniteGraphPair.levelSize (rows false) k := by decide
  /-- The duals of the vertices of an even depth form an involution. -/
  duals_duals : ∀ s, ∀ k ≤ (rows s).length, Even k →
    ((duals s).getD (k / 2) []).length = FiniteGraphPair.levelSize (rows s) k ∧
    ∀ i < FiniteGraphPair.levelSize (rows s) k, ∃ j < FiniteGraphPair.levelSize (rows s) k,
      ((duals s).getD (k / 2) []).getD i 0 = j + 1 ∧
      ((duals s).getD (k / 2) []).getD j 0 = i + 1 := by decide

namespace FiniteGraphPair

variable (P : FiniteGraphPair)

/-- The vertices of one of the two graphs: a depth and a place in the order of this depth. -/
abbrev Vertex (s : Bool) : Type :=
  Σ k : Fin ((P.rows s).length + 1), Fin (levelSize (P.rows s) k)

/-- The number of edges from the vertex at the place `j` of depth `k + 1` to the vertex at the
place `i` of depth `k`. -/
def edges (s : Bool) (k i j : ℕ) : ℕ := (((P.rows s).getD k []).getD j []).getD i 0

/-- The place of the dual of the vertex at the place `i` of the even depth `k`. -/
def dualPlace (s : Bool) (k i : ℕ) : ℕ := ((P.duals s).getD (k / 2) []).getD i 0 - 1

variable {P}

private theorem lt_of_odd {s : Bool} {k i : ℕ} (hk : k < (P.rows s).length + 1)
    (hi : i < levelSize (P.rows s) k) (h : ¬ Even k) : i < levelSize (P.rows !s) k := by
  cases s
  · exact (P.levelSize_odd k (by omega) h).symm ▸ hi
  · exact (P.levelSize_odd k (by omega) h) ▸ hi

private theorem lt_length {s : Bool} {k i : ℕ} (hi : i < levelSize (P.rows s) k) :
    k < (P.rows s).length + 1 := by
  cases k with
  | zero => exact Nat.succ_pos _
  | succ k =>
    by_contra hk
    rw [levelSize, List.getD_eq_default _ _ (by omega)] at hi
    exact absurd hi (by simp)

private theorem dualPlace_spec {s : Bool} {k i : ℕ} (hi : i < levelSize (P.rows s) k)
    (h : Even k) : P.dualPlace s k i < levelSize (P.rows s) k ∧
      P.dualPlace s k (P.dualPlace s k i) = i := by
  obtain ⟨j, hj, h1, h2⟩ := (P.duals_duals s k (Nat.le_of_lt_succ (lt_length hi)) h).2 i hi
  have : P.dualPlace s k i = j := by rw [dualPlace, h1, Nat.add_sub_cancel]
  rw [this]
  exact ⟨hj, by rw [dualPlace, h2, Nat.add_sub_cancel]⟩

variable (P) in
/-- The dual of a vertex: in an even depth the one that the list of duals names, in an odd depth the
one at the same place on the other graph. -/
def dual (x : Σ s, P.Vertex s) : Σ s, P.Vertex s :=
  if h : Even x.2.1.1 then
    ⟨x.1, x.2.1, P.dualPlace x.1 x.2.1 x.2.2, (dualPlace_spec x.2.2.2 h).1⟩
  else ⟨!x.1, ⟨x.2.1, lt_length (lt_of_odd x.2.1.2 x.2.2.2 h)⟩, x.2.2,
    lt_of_odd x.2.1.2 x.2.2.2 h⟩

private theorem dual_of_even {s : Bool} {k : Fin ((P.rows s).length + 1)}
    {i : Fin (levelSize (P.rows s) k)} (h : Even k.1) :
    P.dual ⟨s, k, i⟩ = ⟨s, k, P.dualPlace s k i, (dualPlace_spec i.2 h).1⟩ :=
  dif_pos h

private theorem dual_of_odd {s : Bool} {k : Fin ((P.rows s).length + 1)}
    {i : Fin (levelSize (P.rows s) k)} (h : ¬ Even k.1) :
    P.dual ⟨s, k, i⟩ =
      ⟨!s, ⟨k, lt_length (lt_of_odd k.2 i.2 h)⟩, i, lt_of_odd k.2 i.2 h⟩ :=
  dif_neg h

variable (P)

/-- The **graph pair** with the data of `P`.

See more: amp-classification-subfactors-index p.7 -/
def toGraphPair : GraphPair P.Vertex where
  graph s :=
    { adj := fun v w =>
        if v.1.1 = w.1.1 + 1 then P.edges s w.1 w.2 v.2
        else if w.1.1 = v.1.1 + 1 then P.edges s v.1 v.2 w.2 else 0
      adj_comm := fun v w => by
        split_ifs <;> first | rfl | omega
      base := ⟨0, 0, Nat.one_pos⟩ }
  depth _ v := v.1
  dual := P.dual
  depth_eq_zero s v := by
    obtain ⟨⟨k, hk⟩, i, hi⟩ := v
    refine ⟨fun h => ?_, fun hv => congrArg (fun v : P.Vertex s => v.1.1) hv⟩
    obtain rfl : k = 0 := h
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rfl
  depth_adj s v w h := by
    by_contra hc
    rw [not_or] at hc
    exact h ((if_neg hc.1).trans (if_neg hc.2))
  exists_lower s v h := by
    obtain ⟨⟨k, hk⟩, i, hi⟩ := v
    cases k with
    | zero => exact absurd rfl h
    | succ k =>
      have hi' : i < ((P.rows s).getD k []).length := hi
      obtain ⟨hl, n, hn, hn0⟩ :=
        P.row_ne_zero s k (Nat.lt_of_succ_lt_succ hk) _ (List.getElem_mem hi')
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      refine ⟨⟨⟨k, Nat.lt_of_succ_lt hk⟩, j, hl ▸ hj⟩, ?_, rfl⟩
      have : P.edges s k j i = ((P.rows s).getD k [])[i][j] := by
        rw [edges, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj]
      exact ((if_pos rfl).trans this).trans_ne hn0
  dual_dual x := by
    obtain ⟨s, k, i⟩ := x
    by_cases h : Even k.1
    · rw [dual_of_even h, dual_of_even h]
      exact congrArg (fun i => (⟨s, k, i⟩ : Σ s, P.Vertex s))
        (Fin.ext (dualPlace_spec i.2 h).2)
    · rw [dual_of_odd h, dual_of_odd (by exact h)]
      cases s <;> rfl
  depth_dual x := by
    obtain ⟨s, k, i⟩ := x
    by_cases h : Even k.1
    · rw [dual_of_even h]
    · rw [dual_of_odd h]
  dual_fst x := by
    obtain ⟨s, k, i⟩ := x
    by_cases h : Even k.1
    · rw [dual_of_even h]
      exact iff_of_true rfl h
    · rw [dual_of_odd h]
      exact iff_of_false (Bool.not_ne_self s) h

end FiniteGraphPair

end Published3
