/-
Tests for maximal trees of oriented graphs.
-/
import Canon.Lemmas.Links3.BassSerre.ExistsMaximalTree
import Canon.Published3.BassSerre.MaximalTree
import Mathlib.Order.Minimal

/-!
# Tests for maximal trees

* `minimal_iff`: the maximal trees of a graph with a vertex are the minimal sets of edges that join
  all vertices.
* `exists_isMaximalTree_iff`: the connected graphs with a vertex are those with a maximal tree.
* `exists_potential`: elements of a group on the edges of a maximal tree are differences.
* `segment`, `loop`, `double`: two vertices joined by one edge, one vertex with a loop, and two
  vertices joined by two edges.
-/

namespace Published3.BassSerre.MaximalTreeSanity

variable {V E : Type*} {tail head : E → V}

/-- Without edges nothing is joined. -/
theorem joined_empty {x y : V} (h : Joined tail head ∅ x y) : x = y := by
  induction h with
  | refl => rfl
  | tail _ h _ => exact h.elim fun _ h => h.1.elim

/-- The maximal trees are the minimal sets of edges that join all vertices. -/
theorem minimal_iff [Nonempty V] (T : Set E) :
    IsMaximalTree tail head T ↔ Minimal (fun T => ∀ x y, Joined tail head T x y) T := by
  rw [isMaximalTree_iff, and_iff_right ‹_›]
  refine and_congr_right fun hT => ⟨fun h S hS hST e he => ?_, fun h e he hj => ?_⟩
  · by_contra hn
    refine h e he (Relation.ReflTransGen.mono ?_ _ _ (hS (tail e) (head e)))
    rintro x y ⟨f, hf, hxy⟩
    exact ⟨f, ⟨hST hf, fun h => hn (h ▸ hf)⟩, hxy⟩
  · refine (h (y := T \ {e}) (fun x y => ?_) Set.sdiff_subset he).2 rfl
    induction hT x y with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨f, hf, hxy⟩ := hbc
      refine ih.trans ?_
      by_cases hfe : f = e
      · subst hfe
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hj
        · exact hj.symm
      · exact .single ⟨f, ⟨hf, hfe⟩, hxy⟩

/-- A graph has a maximal tree if and only if it has a vertex and is connected. -/
theorem exists_isMaximalTree_iff : (∃ T, IsMaximalTree tail head T) ↔
    Nonempty V ∧ ∀ x y, Joined tail head Set.univ x y := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨hV, h, -⟩ := isMaximalTree_iff.1 hT
    exact ⟨hV, fun x y => Relation.ReflTransGen.mono (fun _ _ ⟨e, _, h⟩ => ⟨e, trivial, h⟩) _ _
      (h x y)⟩
  · rintro ⟨_, h⟩
    exact exists_isMaximalTree h

/-- Elements of a group on the edges of a maximal tree are differences of elements on the
vertices. -/
theorem exists_potential {T : Set E} (hT : IsMaximalTree tail head T) {H : Type*} [Group H]
    (t : E → H) : ∃ p : V → H, ∀ e ∈ T, p (head e) = p (tail e) * t e := by
  obtain ⟨⟨v⟩, -⟩ := isMaximalTree_iff.1 hT
  obtain ⟨p, -, hp⟩ := hT.exists_potential t v
  exact ⟨p, hp⟩

/-- Two vertices joined by one edge: the edge is the maximal tree. -/
theorem segment (T : Set Unit) :
    IsMaximalTree (fun _ => true) (fun _ => false) T ↔ T = Set.univ := by
  rw [isMaximalTree_iff]
  constructor
  · rintro ⟨-, h, -⟩
    by_contra hn
    have hT : T = ∅ := Set.eq_empty_of_forall_notMem fun _ he =>
      hn (Set.eq_univ_of_forall fun _ => he)
    subst hT
    exact Bool.noConfusion (joined_empty (h true false))
  · rintro rfl
    refine ⟨⟨true⟩, ?_, fun e _ h => ?_⟩
    · rintro (_ | _) (_ | _)
      · exact .refl
      · exact .single ⟨(), trivial, .inr ⟨rfl, rfl⟩⟩
      · exact .single ⟨(), trivial, .inl ⟨rfl, rfl⟩⟩
      · exact .refl
    · rw [show Set.univ \ {e} = ∅ by ext; simp] at h
      exact Bool.noConfusion (joined_empty h)

/-- One vertex with a loop: the maximal tree has no edge. -/
theorem loop (T : Set Unit) : IsMaximalTree (fun _ => ()) (fun _ => ()) T ↔ T = ∅ := by
  rw [isMaximalTree_iff]
  constructor
  · rintro ⟨-, -, h⟩
    exact Set.eq_empty_of_forall_notMem fun e he => h e he .refl
  · rintro rfl
    exact ⟨⟨()⟩, fun _ _ => .refl, fun _ h => h.elim⟩

/-- Two vertices joined by two edges, in different directions: either edge is a maximal tree. -/
theorem double (T : Set Bool) : IsMaximalTree id not T ↔ T = {true} ∨ T = {false} := by
  have h : ∀ e : Bool, ∀ x y, Joined id not {e} x y := by
    rintro (_ | _) (_ | _) (_ | _) <;> first
      | exact .refl
      | exact .single ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
      | exact .single ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
  constructor
  · intro hT
    have hmin := (minimal_iff T).1 hT
    obtain ⟨e, he⟩ : T.Nonempty := Set.nonempty_iff_ne_empty.2 fun h0 => by
      subst h0
      exact Bool.noConfusion (joined_empty (hmin.1 true false))
    have := (hmin.2 (h e) (Set.singleton_subset_iff.2 he)).antisymm (Set.singleton_subset_iff.2 he)
    cases e
    · exact .inr this
    · exact .inl this
  · suffices ∀ e : Bool, IsMaximalTree id not {e} by
      rintro (rfl | rfl)
      exacts [this true, this false]
    intro e
    refine isMaximalTree_iff.2 ⟨⟨true⟩, h e, ?_⟩
    intro f hf hj
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [sdiff_self] at hj
    exact absurd (joined_empty hj) (by cases f <;> decide)

end Published3.BassSerre.MaximalTreeSanity
