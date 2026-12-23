/-
The decomposition of a space with a given defining sequence.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Decompositions given by defining sequences

A decreasing sequence of subsets of a space defines a decomposition of the space: the connected
components of the intersection are its nondegenerate elements, and all other elements are single
points.  A decomposition of `X` gives decompositions of `X × L`, in which it is repeated at the
levels in a subset of `L`.

## Main definitions

* `Published3.sequenceDecomposition M`: the decomposition with the defining sequence `M`.
* `Published3.levelDecomposition r C`: the decomposition `r` repeated at the levels in `C`.
-/

namespace Published3

/-- The **decomposition of a space with the defining sequence** `M 0 ⊇ M 1 ⊇ ⋯`, as the equivalence
relation whose classes are its elements. These are the connected components of the intersection of
the sets `M n` and the single points outside the intersection.

See more: standard textbooks -/
def sequenceDecomposition {X : Type*} [TopologicalSpace X] (M : ℕ → Set X) : Setoid X where
  r x y := x = y ∨ y ∈ connectedComponentIn (⋂ n, M n) x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {x y} h => h.imp Eq.symm fun h => by
        rw [← connectedComponentIn_eq h]
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)
      trans := fun {x y z} h h' => by
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact Or.inr h
          · exact Or.inr (connectedComponentIn_eq h ▸ h') }

/-- The **decomposition of `X × L` at the levels in `C`** that repeats a decomposition `r` of `X`.
Its elements are the sets `A × {t}` for the elements `A` of `r` and `t ∈ C`, and the single points
`(x, t)` with `t ∉ C`.

See more: standard textbooks -/
def levelDecomposition {X L : Type*} (r : Setoid X) (C : Set L) : Setoid (X × L) where
  r p q := p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 ∈ C ∧ r p.1 q.1)
  iseqv :=
    { refl := fun _ => ⟨rfl, Or.inl rfl⟩
      symm := fun ⟨h, h'⟩ => ⟨h.symm, h'.imp Eq.symm fun ⟨h1, h2⟩ => ⟨h ▸ h1, r.symm h2⟩⟩
      trans := fun {p q s} ⟨h, h'⟩ ⟨g, g'⟩ => ⟨h.trans g, by
        rcases h' with h' | ⟨h1, h2⟩
        · rw [h', h]
          exact g'
        · exact Or.inr ⟨h1, g'.elim (fun g' => g' ▸ h2) fun g' => r.trans h2 g'.2⟩⟩ }

end Published3
