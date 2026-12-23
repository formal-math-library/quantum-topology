/-
Tests for elementary homotopies of edge paths.
-/
import Canon.Lemmas.Links2.SimplicialPath.Moves
import Canon.Lemmas.Links3.SimplicialComplex.EdgePathGroup
import Canon.Published3.SimplicialComplex.EdgePath
import Canon.Published3.SimplicialComplex.EdgePathMoves
import Mathlib.Tactic

/-!
# Tests for elementary homotopies of edge paths

* Two edge paths with the same ends are related by some number of moves exactly when they are
  homotopic in the two-skeleton.
* Being related by at most `n` moves is symmetric, and the numbers of moves add up.  No move is
  needed exactly for equal paths, and every move changes the length by one.
* The moves take edge paths to edge paths with the same ends.
* Around a triangle of the complex a closed path becomes constant after three moves, and not
  earlier; around the boundary of a triangle that is not filled it never does.
* Paths that are related by moves have the same value in the group of edges and triangles.
-/

namespace Published3.SimplicialComplex.EdgePathMovesSanity

open Published2 Published2.SimplicialPath

variable {V : Type*} {K : AbstractSimplicialComplex V} {m n : ℕ} {p p' p'' : List V}

/-- No move is needed exactly for equal paths. -/
theorem movesWithin_zero_iff : MovesWithin K 0 p p' ↔ p = p' := by
  rw [MovesWithin, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]

/-- One move may be taken in either direction. -/
theorem movesWithin_one_iff :
    MovesWithin K 1 p p' ↔ p = p' ∨ ElementaryMove K p p' ∨ ElementaryMove K p' p := by
  rw [MovesWithin, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq, SimpleGraph.fromRel_adj]
  tauto

/-- The relation is symmetric. -/
theorem movesWithin_comm : MovesWithin K n p p' ↔ MovesWithin K n p' p := by
  rw [MovesWithin, MovesWithin, SimpleGraph.edist_comm]

/-- The numbers of moves add up. -/
theorem movesWithin_add (h : MovesWithin K m p p') (h' : MovesWithin K n p' p'') :
    MovesWithin K (m + n) p p'' := by
  rw [MovesWithin, Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add h h')

/-- Related paths are joined by a series of at most `n` moves. -/
theorem exists_walk (h : MovesWithin K n p p') :
    ∃ w : (SimpleGraph.fromRel (ElementaryMove K)).Walk p p', w.length ≤ n := by
  have hr := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
  exact ⟨w, by rw [MovesWithin, ← hw] at h; exact_mod_cast h⟩

/-- A function that no move changes is constant on related paths. -/
theorem eq_of_movesWithin {β : Type*} (f : List V → β)
    (hf : ∀ p p', ElementaryMove K p p' → f p = f p') (h : MovesWithin K n p p') : f p = f p' := by
  obtain ⟨w, -⟩ := exists_walk h
  clear h
  induction w with
  | nil => rfl
  | cons h _ ih =>
    rw [SimpleGraph.fromRel_adj] at h
    exact (h.2.elim (hf _ _) fun h => (hf _ _ h).symm).trans ih

/-- **Homotopic edge paths.**  Two edge paths with the same ends are related by some number of moves
exactly when they are homotopic in the two-skeleton. -/
theorem exists_movesWithin_iff {v w : V} {p q : (twoSkeleton K).Walk v w} :
    (∃ n, MovesWithin K n p.support q.support) ↔
      SimpleGraph.WalkHomotopic (twoSkeleton K).cells p q := by
  rw [← eqvGen_support_iff]
  refine ⟨fun ⟨n, h⟩ => Quot.eqvGen_exact (eq_of_movesWithin (Quot.mk (ElementaryMove K))
    (fun _ _ => Quot.sound) h), fun h => ?_⟩
  generalize p.support = p, q.support = q at h
  induction h with
  | rel _ _ h => exact ⟨1, movesWithin_one_iff.2 (.inr (.inl h))⟩
  | refl _ => exact ⟨0, movesWithin_zero_iff.2 rfl⟩
  | symm _ _ _ ih => exact ih.imp fun _ => movesWithin_comm.1
  | trans _ _ _ _ _ ih ih' => exact ⟨_, movesWithin_add ih.choose_spec ih'.choose_spec⟩

/-- The moves take edge paths to edge paths with the same ends. -/
theorem isEdgePath_iff {v w : V} (h : MovesWithin K n p p') :
    IsEdgePath K.toPreAbstractSimplicialComplex v w p ↔
      IsEdgePath K.toPreAbstractSimplicialComplex v w p' := by
  refine iff_of_eq (eq_of_movesWithin (fun p => IsEdgePath K.toPreAbstractSimplicialComplex v w p)
    (fun _ _ h => propext ?_) h)
  have hv (x : V) : ∃ s ∈ K.faces, x ∈ s ∧ x ∈ s := ⟨{x}, K.singleton_mem x, by simp⟩
  obtain ⟨l, r, x⟩ | ⟨l, r, hs, hx, hy, hz⟩ := h <;>
    refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · cases l <;> simp
  · simp [List.getLast?_append, List.getLast?_cons_cons]
  · rw [List.isChain_split, List.isChain_cons_cons, List.isChain_split (l₁ := l) (l₂ := r)]
    tauto
  · cases l <;> simp
  · simp [List.getLast?_append, List.getLast?_cons_cons]
  · rw [List.isChain_split, List.isChain_split (l₁ := l) (l₂ := _ :: r), List.isChain_cons_cons,
      List.isChain_cons_cons, List.isChain_cons_cons]
    exact and_congr Iff.rfl ⟨fun h => ⟨⟨_, hs, hx, hz⟩, h.2.2⟩,
      fun h => ⟨⟨_, hs, hx, hy⟩, ⟨_, hs, hy, hz⟩, h.2⟩⟩

/-- Every move changes the length of the path by one. -/
theorem length_le_of_movesWithin (h : MovesWithin K n p p') : p.length ≤ p'.length + n := by
  obtain ⟨w, hw⟩ := exists_walk h
  clear h
  induction w generalizing n with
  | nil => exact Nat.le_add_right _ _
  | cons h w ih =>
    rw [SimpleGraph.Walk.length_cons] at hw
    have h1 := ih le_rfl
    have h2 : ∀ q q' : List V, ElementaryMove K q q' → q.length = q'.length + 1 := by
      rintro _ _ (⟨l, l', a⟩ | ⟨l, l', -⟩) <;> simp <;> omega
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h <;> have h3 := h2 _ _ h <;> omega

/-- The boundary of a triangle of the complex becomes constant after three moves. -/
theorem movesWithin_triangle {s : Finset V} (hs : s ∈ K) {a b c : V} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) : MovesWithin K 3 [a, b, c, a] [a] := by
  have h1 : MovesWithin K 1 [a, b, c, a] [a, c, a] :=
    movesWithin_one_iff.2 (.inr (.inl (.triangle [] [a] hs ha hb hc)))
  have h2 : MovesWithin K 1 [a, c, a] [a, a] :=
    movesWithin_one_iff.2 (.inr (.inl (.triangle [] [] hs ha hc ha)))
  have h3 : MovesWithin K 1 [a, a] [a] :=
    movesWithin_one_iff.2 (.inr (.inl (.repetition [] [] a)))
  exact movesWithin_add (movesWithin_add h1 h2) h3

/-- The boundary of a triangle does not become constant after two moves. -/
theorem not_movesWithin_two (a b c : V) : ¬ MovesWithin K 2 [a, b, c, a] [a] := fun h => by
  have h1 := length_le_of_movesWithin h
  simp at h1

/-- The product of the values of a function of the edges along an edge path. -/
def pathProd {G : Type*} [Group G] (f : V → V → G) : List V → G
  | a :: b :: l => f a b * pathProd f (b :: l)
  | _ => 1

/-- The product is multiplicative at every vertex of the path. -/
theorem pathProd_append {G : Type*} [Group G] (f : V → V → G) (l l' : List V) (a : V) :
    pathProd f (l ++ a :: l') = pathProd f (l ++ [a]) * pathProd f (a :: l') := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons b l ih =>
    cases l with
    | nil => exact congrArg (· * _) (mul_one (f b a)).symm
    | cons c l => exact (congrArg (f b c * ·) ih).trans (mul_assoc _ _ _).symm

/-- Moves do not change the product of a function that respects the triangles. -/
theorem pathProd_eq_of_movesWithin {G : Type*} [Group G] {f : V → V → G}
    (hf : ∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, f a b * f b c = f a c) (h : MovesWithin K n p p') :
    pathProd f p = pathProd f p' := by
  refine eq_of_movesWithin (pathProd f) ?_ h
  rintro _ _ (⟨l, l', a⟩ | ⟨l, l', hs, ha, hb, hc⟩) <;>
    refine (pathProd_append f l _ _).trans (Eq.trans ?_ (pathProd_append f l _ _).symm)
  · have h1 : f a a = 1 := mul_eq_left.1
      (hf {a} (K.singleton_mem a) a (by simp) a (by simp) a (by simp))
    simp only [pathProd]
    rw [h1, one_mul]
  · simp only [pathProd]
    rw [← hf _ hs _ ha _ hb _ hc, mul_assoc]

/-- Paths that are related by moves have the same value in the group that the edges and triangles
present. -/
theorem edgeValue_eq_of_movesWithin (T : SimpleGraph V) (h : MovesWithin K n p p') :
    pathProd (edgeValue K.toPreAbstractSimplicialComplex T) p =
      pathProd (edgeValue K.toPreAbstractSimplicialComplex T) p' :=
  pathProd_eq_of_movesWithin (fun _ hs _ ha _ hb _ hc => edgeValue_mul hs ha hb hc) h

/-- In the boundary of a triangle, which is not filled, the closed path around it does not become
constant. -/
theorem not_movesWithin_boundary {K : AbstractSimplicialComplex (Fin 3)} (hK : Finset.univ ∉ K) :
    ¬ MovesWithin K n [0, 1, 2, 0] [0] := fun h => by
  have h1 := pathProd_eq_of_movesWithin
    (f := fun a b : Fin 3 => Multiplicative.ofAdd
      (if b = a + 1 then (1 : ℤ) else if a = b + 1 then -1 else 0)) (fun s hs => by
        have h2 : s ≠ Finset.univ := fun h => hK (h ▸ hs)
        clear hs
        revert s
        decide) h
  exact absurd h1 (by decide)

end Published3.SimplicialComplex.EdgePathMovesSanity
