/-
Tests for inverted edges and the subdivision of edges.
-/
import Canon.Published3.Graph.InvertedEdge
import Canon.Published3.Graph.SubdivideEdge
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Tests for inverted edges

* The exchange of the two ends inverts the edge of a segment, which gets a midpoint; a group that
  acts trivially inverts no edge.
* The subdivision of no edge does not change the graph.
* A group that acts on the graph acts on the graph with all edges subdivided, and without
  inversions.  It is enough to subdivide the inverted edges.
* With all edges subdivided, every edge leads from a vertex of the graph to a midpoint.
* A tree stays a tree.
* The subdivision of one edge agrees with the one for graphs with multiple edges.
-/

namespace Published3.InvertedEdgeSanity

open SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V} {G : Type*} [Group G] [MulAction G V]

theorem isInvertedEdge_mk_iff {v w : V} :
    IsInvertedEdge Γ G s(v, w) ↔ Γ.Adj v w ∧ ∃ g : G, g • v = w ∧ g • w = v := by
  refine and_congr Iff.rfl ⟨?_, fun ⟨g, h⟩ => ⟨g, v, w, rfl, h⟩⟩
  rintro ⟨g, a, b, he, h1, h2⟩
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨g, h1, h2⟩, ⟨g, h2, h1⟩]

/-- A group that fixes all vertices inverts no edge. -/
theorem not_isInvertedEdge_of_fixes (h : ∀ (g : G) (v : V), g • v = v) (e : Sym2 V) :
    ¬ IsInvertedEdge Γ G e := by
  induction e with
  | _ v w =>
    rw [isInvertedEdge_mk_iff]
    rintro ⟨hvw, g, h1, -⟩
    exact hvw.ne ((h g v).symm.trans h1)

/-- The subdivision of no edge does not change the graph. -/
theorem nonempty_iso_empty : Nonempty (subdivideEdges Γ ∅ ≃g Γ) :=
  ⟨{ toEquiv := Equiv.sumEmpty _ _
     map_rel_iff' := by
       rintro (v | e) (w | f)
       exacts [⟨fun hvw => ⟨hvw, id⟩, fun hvw => hvw.1⟩, f.2.elim, e.2.elim, e.2.elim] }⟩

section Action

variable (hΓ : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))

include hΓ in
theorem map_mem_edgeSet {e : Sym2 V} (he : e ∈ Γ.edgeSet) (g : G) :
    e.map (g • ·) ∈ Γ.edgeSet := by
  induction e with
  | _ v w => exact hΓ g v w he

include hΓ in
theorem IsInvertedEdge.map {e : Sym2 V} (he : IsInvertedEdge Γ G e) (h : G) :
    IsInvertedEdge Γ G (e.map (h • ·)) := by
  induction e with
  | _ v w =>
    rw [isInvertedEdge_mk_iff] at he
    obtain ⟨hvw, g, h1, h2⟩ := he
    rw [Sym2.map_mk, isInvertedEdge_mk_iff]
    exact ⟨hΓ h v w hvw, h * g * h⁻¹, by simp [mul_smul, h1], by simp [mul_smul, h2]⟩

variable {S : Set Γ.edgeSet}
  (hS : ∀ (g : G) (e : Γ.edgeSet), e ∈ S → ⟨e.1.map (g • ·), map_mem_edgeSet hΓ e.2 g⟩ ∈ S)

/-- The action of the group on the vertices of the subdivided graph, when the set of the subdivided
edges is stable. -/
@[instance_reducible]
def subdivisionAction : MulAction G (V ⊕ S) where
  smul g := Sum.map (g • ·) fun e => ⟨_, hS g e.1 e.2⟩
  one_smul := by
    rintro (v | e)
    · exact congrArg Sum.inl (one_smul G v)
    · refine congrArg Sum.inr (Subtype.ext (Subtype.ext ?_))
      simp
  mul_smul g h := by
    rintro (v | e)
    · exact congrArg Sum.inl (mul_smul g h v)
    · refine congrArg Sum.inr (Subtype.ext (Subtype.ext ?_))
      simp [Sym2.map_map, mul_smul]

/-- The group acts on the subdivided graph by automorphisms. -/
theorem adj_smul (g : G) (x y : V ⊕ S) (h : (subdivideEdges Γ S).Adj x y) :
    (subdivideEdges Γ S).Adj ((subdivisionAction hΓ hS).smul g x)
      ((subdivisionAction hΓ hS).smul g y) := by
  rcases x with v | e <;> rcases y with w | f
  · refine ⟨hΓ g v w h.1, fun h' => h.2 ?_⟩
    simpa using hS g⁻¹ _ h'
  · exact Sym2.mem_map.2 ⟨v, h, rfl⟩
  · exact Sym2.mem_map.2 ⟨w, h, rfl⟩
  · exact h

/-- When all inverted edges are subdivided, the group acts on the subdivided graph without
inversions. -/
theorem not_isInvertedEdge_subdivideEdges (hi : ∀ e : Γ.edgeSet, IsInvertedEdge Γ G e.1 → e ∈ S)
    (e : Sym2 (V ⊕ S)) :
    letI := subdivisionAction hΓ hS
    ¬ IsInvertedEdge (subdivideEdges Γ S) G e := by
  let := subdivisionAction hΓ hS
  induction e with
  | _ x y =>
    rw [isInvertedEdge_mk_iff]
    rintro ⟨h, g, h1, h2⟩
    rcases x with v | e <;> rcases y with w | f
    · exact h.2 (hi _ (isInvertedEdge_mk_iff.2 ⟨h.1, g, Sum.inl.inj h1, Sum.inl.inj h2⟩))
    · exact Sum.inl_ne_inr h1
    · exact Sum.inr_ne_inl h1
    · exact h

/-- The group acts without inversions on the graph with all edges subdivided. -/
theorem not_isInvertedEdge_univ (e : Sym2 (V ⊕ (Set.univ : Set Γ.edgeSet))) :
    letI := subdivisionAction hΓ (S := Set.univ) fun _ _ _ => trivial
    ¬ IsInvertedEdge (subdivideEdges Γ Set.univ) G e :=
  not_isInvertedEdge_subdivideEdges hΓ _ (fun _ _ => trivial) e

/-- The group acts without inversions on the graph with the inverted edges subdivided. -/
theorem not_isInvertedEdge_inverted (e : Sym2 (V ⊕ {e : Γ.edgeSet | IsInvertedEdge Γ G e.1})) :
    letI := subdivisionAction hΓ (S := {e : Γ.edgeSet | IsInvertedEdge Γ G e.1})
      fun g _ he => IsInvertedEdge.map hΓ he g
    ¬ IsInvertedEdge (subdivideEdges Γ {e : Γ.edgeSet | IsInvertedEdge Γ G e.1}) G e :=
  not_isInvertedEdge_subdivideEdges hΓ _ (fun _ => id) e

end Action

/-- With all edges subdivided, every edge leads from a vertex of the graph to a midpoint. -/
theorem isRight_ne_of_adj_univ {x y : V ⊕ (Set.univ : Set Γ.edgeSet)}
    (h : (subdivideEdges Γ Set.univ).Adj x y) : x.isRight ≠ y.isRight := by
  rcases x with v | e <;> rcases y with w | f
  exacts [(h.2 trivial).elim, Bool.false_ne_true, Bool.false_ne_true.symm, h.elim]

section Tree

variable {S : Set Γ.edgeSet}

/-- An edge is a bridge when the vertices can be divided into two parts such that no other edge
leads from one part to the other. -/
theorem isBridge_of_cut {W : Type*} {Δ : SimpleGraph W} {a b : W} (P : W → Prop)
    (h : ∀ x y, Δ.Adj x y → s(x, y) ≠ s(a, b) → P x → P y) (ha : P a) (hb : ¬ P b) :
    Δ.IsBridge s(a, b) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  suffices ∀ x y : W, (Δ.deleteEdges {s(a, b)}).Walk x y → P x → P y from hb (this a b p ha)
  intro x y p
  induction p with
  | nil => exact id
  | cons hxy _ ih =>
    rw [deleteEdges_adj] at hxy
    exact fun hx => ih (h _ _ hxy.1 hxy.2 hx)

theorem reachable_of_adj {v w : V} (h : Γ.Adj v w) :
    (subdivideEdges Γ S).Reachable (.inl v) (.inl w) := by
  by_cases he : (⟨s(v, w), h⟩ : Γ.edgeSet) ∈ S
  · exact (Adj.reachable (show (subdivideEdges Γ S).Adj (.inl v) (.inr ⟨_, he⟩) from
      Sym2.mem_mk_left v w)).trans (Adj.reachable
        (show (subdivideEdges Γ S).Adj (.inr ⟨_, he⟩) (.inl w) from Sym2.mem_mk_right v w))
  · exact Adj.reachable (show (subdivideEdges Γ S).Adj (.inl v) (.inl w) from ⟨h, he⟩)

/-- The subdivision of a connected graph is connected. -/
theorem connected_subdivideEdges (h : Γ.Connected) : (subdivideEdges Γ S).Connected := by
  have h1 : ∀ v w : V, (subdivideEdges Γ S).Reachable (.inl v) (.inl w) := by
    intro v w
    obtain ⟨p⟩ := h.preconnected v w
    induction p with
    | nil => exact .refl _
    | cons hvw _ ih => exact (reachable_of_adj hvw).trans ih
  have h2 : ∀ x : V ⊕ S, ∃ v, (subdivideEdges Γ S).Reachable x (.inl v) := by
    rintro (v | ⟨⟨e, he⟩, hS⟩)
    · exact ⟨v, .refl _⟩
    · induction e with
      | _ v w => exact ⟨v, Adj.reachable (Sym2.mem_mk_left v w)⟩
  have := h.nonempty
  refine ⟨fun x y => ?_⟩
  obtain ⟨v, hv⟩ := h2 x
  obtain ⟨w, hw⟩ := h2 y
  exact hv.trans ((h1 v w).trans hw.symm)

/-- The two sides of an edge of a forest. -/
theorem exists_cut (h : Γ.IsAcyclic) {a b : V} (hab : Γ.Adj a b) :
    ∃ P : V → Prop, P a ∧ ¬ P b ∧ ∀ v w, Γ.Adj v w → s(v, w) ≠ s(a, b) → (P v ↔ P w) := by
  have hb := isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 h hab)
  refine ⟨fun v => (Γ.deleteEdges {s(a, b)}).Reachable a v, .refl _, hb, fun v w hvw hne => ?_⟩
  have : (Γ.deleteEdges {s(a, b)}).Adj v w := (deleteEdges_adj ..).2 ⟨hvw, hne⟩
  exact ⟨fun h => h.trans this.reachable, fun h => h.trans this.symm.reachable⟩

/-- Two vertices of an edge other than `s(a, b)` are on the same side. -/
theorem side_iff {P : V → Prop} {a b : V}
    (hP : ∀ v w, Γ.Adj v w → s(v, w) ≠ s(a, b) → (P v ↔ P w)) {f : Sym2 V} (hf : f ∈ Γ.edgeSet)
    (hne : f ≠ s(a, b)) {v w : V} (hv : v ∈ f) (hw : w ∈ f) : P v ↔ P w := by
  by_cases hvw : v = w
  · rw [hvw]
  · have : f = s(v, w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩
    subst this
    exact hP v w hf hne

/-- The subdivision of a tree is a tree. -/
theorem isTree_subdivideEdges (h : Γ.IsTree) : (subdivideEdges Γ S).IsTree := by
  refine ⟨connected_subdivideEdges h.connected, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  have hold : ∀ a b : V, ∀ hab : Γ.Adj a b, ⟨s(a, b), hab⟩ ∉ S →
      (subdivideEdges Γ S).IsBridge s(.inl a, .inl b) := by
    intro a b hab hn
    obtain ⟨P, ha, hb, hP⟩ := exists_cut h.isAcyclic hab
    refine isBridge_of_cut (Sum.elim P fun e => ∃ v ∈ e.1.1, P v) ?_ ha hb
    rintro (v | e) (w | f) hvw hne hv
    · refine (hP v w hvw.1 fun h' => hne ?_).1 hv
      simpa using congrArg (Sym2.map (Sum.inl (β := S))) h'
    · exact ⟨v, hvw, hv⟩
    · obtain ⟨z, hz, hPz⟩ := hv
      refine (side_iff hP e.1.2 (fun h' => hn ?_) hz hvw).1 hPz
      rw [← (Subtype.ext h' : e.1 = ⟨s(a, b), hab⟩)]
      exact e.2
    · exact hvw.elim
  have hnew : ∀ (a : V) (e : S), a ∈ e.1.1 →
      (subdivideEdges Γ S).IsBridge s(.inl a, .inr e) := by
    rintro a ⟨⟨e, he⟩, hS⟩ hae
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hae
    obtain ⟨P, ha, hb, hP⟩ := exists_cut h.isAcyclic he
    refine isBridge_of_cut (Sum.elim P fun f => f.1.1 ≠ s(a, b) ∧ ∃ v ∈ f.1.1, P v) ?_ ha
      fun h' => h'.1 rfl
    rintro (v | f) (w | f') hvw hne hv
    · refine (hP v w hvw.1 fun h' => hvw.2 ?_).1 hv
      rwa [(Subtype.ext h' : (⟨s(v, w), hvw.1⟩ : Γ.edgeSet) = ⟨s(a, b), he⟩)]
    · refine ⟨fun h' => hne ?_, v, hvw, hv⟩
      have hva : v = a := by
        have : v ∈ s(a, b) := h' ▸ hvw
        rcases Sym2.mem_iff.1 this with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hv) hb
      subst hva
      exact congrArg (fun f => s(Sum.inl v, Sum.inr f)) (Subtype.ext (Subtype.ext h'))
    · obtain ⟨hf, z, hz, hPz⟩ := hv
      exact (side_iff hP f.1.2 hf hz hvw).1 hPz
    · exact hvw.elim
  rintro (a | e) (b | f) hab
  · exact hold a b hab.1 hab.2
  · exact hnew a f hab
  · rw [Sym2.eq_swap]
    exact hnew b e hab
  · exact hab.elim

end Tree

section Segment

/-! The segment with the vertices `false` and `true`, on which all permutations act. -/

/-- The exchange of its ends inverts the edge of the segment. -/
theorem isInvertedEdge_segment :
    IsInvertedEdge (⊤ : SimpleGraph Bool) (Equiv.Perm Bool) s(false, true) :=
  ⟨Bool.false_ne_true, Equiv.swap false true, false, true, rfl, Equiv.swap_apply_left _ _,
    Equiv.swap_apply_right _ _⟩

/-- The trivial group does not invert it. -/
theorem not_isInvertedEdge_segment :
    ¬ IsInvertedEdge (⊤ : SimpleGraph Bool) (⊥ : Subgroup (Equiv.Perm Bool)) s(false, true) := by
  refine not_isInvertedEdge_of_fixes ?_ _
  intro g v
  rw [Subsingleton.elim g 1, one_smul]

/-- Two points without an edge have none that is inverted. -/
theorem not_isInvertedEdge_bot :
    ¬ IsInvertedEdge (⊥ : SimpleGraph Bool) (Equiv.Perm Bool) s(false, true) :=
  fun h => h.1

/-- The rotations of a triangle move its edges but invert none. -/
theorem not_isInvertedEdge_triangle (v w : Multiplicative (ZMod 3)) :
    ¬ IsInvertedEdge (⊤ : SimpleGraph (Multiplicative (ZMod 3))) (Multiplicative (ZMod 3))
      s(v, w) := by
  rw [isInvertedEdge_mk_iff]
  rintro ⟨hne, g, rfl, h⟩
  have hg : ∀ g : ZMod 3, g + g = 0 → g = 0 := by decide
  have h2 : g * g = 1 := mul_right_cancel (b := v) (by rw [mul_assoc, one_mul]; exact h)
  have h1 : g = 1 := hg g h2
  exact hne.ne (by rw [h1, one_smul])

/-- The ends of the subdivided segment are no longer joined by an edge. -/
theorem not_adj_segment :
    ¬ (subdivideEdges (⊤ : SimpleGraph Bool) Set.univ).Adj (.inl false) (.inl true) :=
  fun h => h.2 trivial

/-- They stay joined when the edge is not subdivided. -/
theorem adj_segment_empty :
    (subdivideEdges (⊤ : SimpleGraph Bool) ∅).Adj (.inl false) (.inl true) :=
  ⟨Bool.false_ne_true, id⟩

/-- Both ends of the segment are joined to its midpoint. -/
theorem adj_midpoint (b : Bool) :
    (subdivideEdges (⊤ : SimpleGraph Bool) Set.univ).Adj (.inl b)
      (.inr ⟨⟨s(false, true), Bool.false_ne_true⟩, trivial⟩) := by
  change b ∈ s(false, true)
  cases b <;> simp

end Segment

/-- The subdivision of one edge agrees with the one for graphs with multiple edges. -/
theorem adj_subdivideEdge_iff {β : Type*} {H : Graph V β} {e : β} {x y : V} (h : H.IsLink e x y)
    (hH : ∀ v w, H.Adj v w ↔ Γ.Adj v w) (he : ∀ f, H.IsLink f x y → f = e) (hxy : Γ.Adj x y)
    (a b : V ⊕ ({⟨s(x, y), hxy⟩} : Set Γ.edgeSet)) :
    (subdivideEdge h).Adj (Sum.elim some (fun _ => none) a) (Sum.elim some (fun _ => none) b) ↔
      (subdivideEdges Γ {⟨s(x, y), hxy⟩}).Adj a b := by
  have key : ∀ v : V, (subdivideEdge h).Adj (some v) none ↔ v ∈ s(x, y) := by
    intro v
    rw [Sym2.mem_iff]
    constructor
    · rintro ⟨_ | f, h1⟩
      · exact .inr (by simpa using Sym2.eq_iff.1 h1)
      · rcases h1 with ⟨-, h1⟩ | ⟨-, a, b, -, -, h1⟩
        · exact .inl (by simpa using Sym2.eq_iff.1 h1)
        · cases h1
    · rintro (rfl | rfl)
      exacts [⟨some e, .inl ⟨rfl, rfl⟩⟩, ⟨none, rfl⟩]
  rcases a with v | ⟨_, rfl⟩ <;> rcases b with w | ⟨_, rfl⟩
  · constructor
    · rintro ⟨_ | f, h1⟩
      · exact absurd (Sym2.eq_iff.1 h1) (by simp)
      · rcases h1 with ⟨-, h1⟩ | ⟨hf, a, b, h1, h2, h3⟩
        · exact absurd (Sym2.eq_iff.1 h1) (by simp)
        · cases h2
          cases h3
          refine ⟨(hH _ _).1 h1.adj, fun h4 => hf (he f ?_)⟩
          rcases Sym2.eq_iff.1 (congrArg Subtype.val h4) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h1, h1.symm]
    · rintro ⟨h1, h2⟩
      obtain ⟨f, hf⟩ := (hH v w).2 h1
      refine ⟨some f, .inr ⟨?_, v, w, hf, rfl, rfl⟩⟩
      rintro rfl
      refine h2 (Subtype.ext (Sym2.eq_iff.2 ?_))
      exact hf.eq_and_eq_or_eq_and_eq h
  · exact key v
  · exact ⟨fun h1 => (key w).1 h1.symm, fun h1 => ((key w).2 h1).symm⟩
  · refine iff_of_false ?_ id
    rintro ⟨_ | f, h1⟩
    · exact absurd (Sym2.eq_iff.1 h1) (by simp)
    · rcases h1 with ⟨-, h1⟩ | ⟨-, a, b, -, h1, -⟩
      · exact absurd (Sym2.eq_iff.1 h1) (by simp)
      · cases h1

end Published3.InvertedEdgeSanity
