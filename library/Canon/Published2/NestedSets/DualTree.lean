/-
Dunwoody's tree of a nested family of sets and its barycentric subdivision.
-/
import Canon.Published2.NestedSets.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Dunwoody's tree

The half-trees of a tree, that is the vertices on one side of an edge, form a nested family.
Dunwoody's construction goes back: a nested family `E` of subsets of a set is the set of oriented
edges of a tree. The complement of a member is the same edge with the opposite orientation, and an
edge points into the side that the member stands for. Its head is the vertex where it ends. Another
edge `B` ends there as well when the complement of `B` is the next smaller member inside `A`.

## Main definitions

* `Published2.NestedSets.HasSameHead E A B`: the members `A` and `B` of `E` end at the same vertex.
* `Published2.NestedSets.Vertex E`: the vertices of the tree, which are the heads of the members.
* `Published2.NestedSets.Edge E`: the edges without orientation.
* `Published2.NestedSets.tree E`: the tree.
* `Published2.NestedSets.IsEnd E v e`: the vertex `v` is an end of the edge `e`.
* `Published2.NestedSets.subdividedTree E`: the barycentric subdivision of the tree.
-/

namespace Published2.NestedSets

variable {X : Type*} (E : Set (Set X))

/-- Two members `A` and `B` of a family `E` of sets **have the same head** if they are equal, or if
the complement of `B` is a proper subset of `A` and no member of `E` lies strictly between them.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Section 3.4, Theorem
3.5 and after (after Dunwoody, 1979) -/
def HasSameHead (A B : E) : Prop :=
  A = B ∨ (B : Set X)ᶜ ⊂ A ∧ ∀ C ∈ E, (B : Set X)ᶜ ⊆ C → C ⊆ A → C = (B : Set X)ᶜ ∨ C = A

/-- The **vertices of Dunwoody's tree** of a nested family `E`: the classes of members of `E` with
the same head.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Section 3.4, Theorem
3.5 and after (after Dunwoody, 1979)
Convention: the empty family has no vertices. -/
def Vertex : Type _ :=
  Quot (HasSameHead E)

/-- The **edges of Dunwoody's tree** of a nested family `E`, without orientation: the unordered
pairs made of a member of `E` and its complement.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Section 3.4, Theorem
3.5 and after (after Dunwoody, 1979) -/
def Edge : Type _ :=
  {e : Sym2 (Set X) // ∃ A ∈ E, e = s(A, Aᶜ)}

/-- **Dunwoody's tree** of a nested family `E`: two different vertices are adjacent if they are the
heads of a member of `E` and of its complement.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Section 3.4, Theorem
3.5 and after (after Dunwoody, 1979) -/
def tree : SimpleGraph (Vertex E) where
  Adj v w := v ≠ w ∧ ∃ A B : E, (B : Set X) = (A : Set X)ᶜ ∧ Quot.mk _ A = v ∧ Quot.mk _ B = w
  symm := ⟨fun _ _ ⟨h, A, B, hAB, hA, hB⟩ => ⟨h.symm, B, A, by rw [hAB, compl_compl], hB, hA⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The vertex `v` of Dunwoody's tree is an **end** of the edge `e`: it is the head of one of the
two members of which `e` consists.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Section 3.4, Theorem
3.5 and after (after Dunwoody, 1979) -/
def IsEnd (v : Vertex E) (e : Edge E) : Prop :=
  ∃ A : E, Quot.mk _ A = v ∧ e.1 = s((A : Set X), (A : Set X)ᶜ)

/-- The **barycentric subdivision of Dunwoody's tree**: its vertices are the vertices and the edges
of the tree, an edge standing for its midpoint, and each edge is adjacent to its two ends.

See more: standard textbooks -/
def subdividedTree : SimpleGraph (Vertex E ⊕ Edge E) where
  Adj x y := match x, y with
    | .inl v, .inr e => IsEnd E v e
    | .inr e, .inl v => IsEnd E v e
    | _, _ => False
  symm := ⟨by rintro (v | e) (w | f) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) h <;> exact h⟩

end Published2.NestedSets
