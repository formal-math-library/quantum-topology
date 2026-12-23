/-
Lisca's subsets of the diagonal lattice: linear, standard and irreducible subsets.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Lisca's subsets of the diagonal lattice

Lisca classifies the lens spaces that bound rational balls by embeddings of linear lattices into the
lattice `𝐃ⁿ`, the group `ℤⁿ` with the product `v · w = -∑ i, v i * w i`.  The images of the vertices
are `n` vectors `v₁`, …, `vₙ` of `𝐃ⁿ`, here a family `v : Fin n → Fin n → ℤ`, where `v i j` is the
coefficient of the `j`-th basis vector in the `i`-th vector.

## Main definitions

* `Published3.Lisca.IsLinearSubset v`: the squares are at most `-2`, neighbours have product `0` or
  `1`, all other pairs are orthogonal.
* `Published3.Lisca.IsStandardSubset v`: moreover all neighbours have product `1`.
* `Published3.Lisca.intersectionGraph v`: an edge joins two vectors with product `1`.
* `Published3.Lisca.IsIrreducible S`: any two vectors are joined by a chain of linked ones.
* `Published3.Lisca.excess v`: Lisca's invariant `I(S)`.
-/

namespace Published3.Lisca

variable {n : ℕ}

/-- The vectors `v₁`, …, `vₙ` of the lattice `𝐃ⁿ` form a **linear subset**: each has a square
`vᵢ · vᵢ ≤ -2`, two neighbours `vᵢ`, `vᵢ₊₁` have the product `0` or `1`, and all other pairs are
orthogonal.

See more: lisca-lens-spaces-rational p.4
Convention: the product of `𝐃ⁿ` is minus the dot product of integer vectors. -/
structure IsLinearSubset (v : Fin n → Fin n → ℤ) : Prop where
  /-- The squares are at most `-2`. -/
  square_le (i : Fin n) : -(v i ⬝ᵥ v i) ≤ -2
  /-- Neighbours have the product `0` or `1`. -/
  neighbour (i j : Fin n) (h : (i : ℕ) + 1 = j) : -(v i ⬝ᵥ v j) = 0 ∨ -(v i ⬝ᵥ v j) = 1
  /-- All other pairs are orthogonal. -/
  orthogonal (i j : Fin n) (h : (i : ℕ) + 1 < j) : -(v i ⬝ᵥ v j) = 0

/-- The vectors `v₁`, …, `vₙ` of the lattice `𝐃ⁿ` form a **standard subset**: each has a square
`vᵢ · vᵢ ≤ -2`, two neighbours `vᵢ`, `vᵢ₊₁` have the product `1`, and all other pairs are
orthogonal.

See more: lisca-lens-spaces-rational p.7
Convention: the product of `𝐃ⁿ` is minus the dot product of integer vectors. -/
structure IsStandardSubset (v : Fin n → Fin n → ℤ) : Prop where
  /-- The squares are at most `-2`. -/
  square_le (i : Fin n) : -(v i ⬝ᵥ v i) ≤ -2
  /-- Neighbours have the product `1`. -/
  neighbour (i j : Fin n) (h : (i : ℕ) + 1 = j) : -(v i ⬝ᵥ v j) = 1
  /-- All other pairs are orthogonal. -/
  orthogonal (i j : Fin n) (h : (i : ℕ) + 1 < j) : -(v i ⬝ᵥ v j) = 0

/-- The **intersection graph** of the vectors `v₁`, …, `vₙ` of the lattice `𝐃ⁿ`: its vertices are
the vectors, and an edge joins `vᵢ` and `vⱼ` when `vᵢ · vⱼ = 1`.

See more: lisca-lens-spaces-rational p.4
Convention: the product of `𝐃ⁿ` is minus the dot product of integer vectors. -/
def intersectionGraph (v : Fin n → Fin n → ℤ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ -(v i ⬝ᵥ v j) = 1
  symm := ⟨fun i j h => ⟨h.1.symm, dotProduct_comm (v i) (v j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two vectors of the lattice `𝐃ⁿ` are **linked** when some vector of square `-1` is orthogonal to
neither of them. -/
def IsLinked (v w : Fin n → ℤ) : Prop :=
  ∃ e : Fin n → ℤ, -(e ⬝ᵥ e) = -1 ∧ -(v ⬝ᵥ e) ≠ 0 ∧ -(w ⬝ᵥ e) ≠ 0

/-- A set `S` of vectors of the lattice `𝐃ⁿ` is **irreducible**: any two of its elements are joined
by a finite sequence of elements of `S` in which each one is linked to the next.

See more: lisca-lens-spaces-rational p.5 -/
def IsIrreducible (S : Set (Fin n → ℤ)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, Relation.ReflTransGen (fun a b => b ∈ S ∧ IsLinked a b) v w

/-- Lisca's invariant `I(S) = ∑ i, (-vᵢ · vᵢ - 3)` of the vectors `v₁`, …, `vₙ` of the lattice
`𝐃ⁿ`.

See more: lisca-lens-spaces-rational p.5
Convention: the product of `𝐃ⁿ` is minus the dot product of integer vectors. -/
def excess (v : Fin n → Fin n → ℤ) : ℤ :=
  ∑ i, (v i ⬝ᵥ v i - 3)

end Published3.Lisca
