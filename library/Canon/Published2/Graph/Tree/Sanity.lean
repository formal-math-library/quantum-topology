import Canon.Lemmas.Links2.Graph.Dart
import Canon.Lemmas.Links2.Graph.Line
import Canon.Lemmas.Links2.Graph.Tree
import Canon.Published2.Graph.Tree

/-!
# Tests for trees

* The trees among the simple graphs are those of Mathlib.
* In a tree there is exactly one reduced edge path between two vertices, and there are no loops and
  no double edges.
* The line is a tree.  A loop, two vertices without an edge, and the empty graph are none.
-/

namespace Published2.Graph.TreeSanity

/-- A simple graph is a tree if and only if it is one for Mathlib. -/
theorem isTree_ofSimpleGraph {V : Type*} (T : SimpleGraph V) :
    IsTree (ofSimpleGraph T) ↔ T.IsTree :=
  isTree_ofSimpleGraph_iff

section

variable {V L : Type*} {Γ : LinkGraph V L}

/-- A graph is a tree if and only if it has a vertex and exactly one reduced edge path leads from
one given vertex to another. -/
theorem isTree_iff_existsUnique :
    IsTree Γ ↔ Nonempty V ∧ ∀ x y, ∃! p, IsEdgePath Γ x p y ∧ IsReduced Γ p :=
  ⟨fun h => ⟨h.nonempty, h.existsUnique⟩, fun ⟨h, h'⟩ => ⟨h, fun x y => (h' x y).exists.imp
    fun _ hp => hp.1, fun {x _} hp hr => (h' x x).unique ⟨hp, hr⟩ ⟨rfl, .nil⟩⟩⟩

/-- A tree has no loops. -/
theorem source_ne_target (h : IsTree Γ) (e : L) : Γ.source e ≠ Γ.target e := fun he =>
  absurd (h.eq_nil (p := [e]) ⟨he, rfl⟩ (.singleton e)) (by simp)

/-- A tree has no double edges. -/
theorem eq_of_ends (h : IsTree Γ) {e f : L} (hs : Γ.source e = Γ.source f)
    (ht : Γ.target e = Γ.target f) : e = f := by
  have := (h.existsUnique (Γ.source e) (Γ.target e)).unique
    (y₁ := [e]) (y₂ := [f]) ⟨⟨rfl, rfl⟩, .singleton e⟩ ⟨⟨hs.symm, ht.symm⟩, .singleton f⟩
  simpa using this

end

/-! ### Examples -/

/-- The line is a tree. -/
theorem isTree_line : IsTree line := Graph.isTree_line

/-- One vertex and one edge, a loop. -/
def loop : LinkGraph Unit Bool where
  reverse := not
  reverse_reverse := Bool.not_not
  reverse_ne := Bool.not_ne_self
  target _ := ()

/-- A loop is no tree. -/
theorem not_isTree_loop : ¬ IsTree loop := fun h => source_ne_target h true rfl

/-- A graph without edges. -/
def discrete (V : Type) : LinkGraph V Empty where
  reverse := Empty.elim
  reverse_reverse e := e.elim
  reverse_ne e := e.elim
  target := Empty.elim

/-- Two vertices without an edge are no tree. -/
theorem not_isTree_discrete : ¬ IsTree (discrete Bool) := fun h => by
  obtain ⟨_ | ⟨e, p⟩, hp⟩ := h.exists_isEdgePath false true
  · exact Bool.false_ne_true hp
  · exact e.elim

/-- One vertex is a tree. -/
theorem isTree_discrete : IsTree (discrete Unit) :=
  ⟨inferInstance, fun _ _ => ⟨[], rfl⟩, fun {_ p} _ _ => by
    cases p with
    | nil => rfl
    | cons e => exact e.elim⟩

/-- The empty graph is no tree. -/
theorem not_isTree_of_isEmpty {V L : Type} [IsEmpty V] (Γ : LinkGraph V L) : ¬ IsTree Γ :=
  fun h => not_isEmpty_iff.2 h.nonempty inferInstance

end Published2.Graph.TreeSanity
