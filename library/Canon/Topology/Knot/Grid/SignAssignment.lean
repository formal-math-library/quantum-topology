/-
Sign assignments on the empty rectangles of a toroidal grid, after Section 4 of Manolescu,
Ozsváth, Szabó and Thurston, *On combinatorial link Floer homology*.
-/
import Canon.Topology.Knot.Grid.Grading
import Mathlib.Algebra.Ring.Int.Units

/-!
# Sign assignments on the empty rectangles of a grid

The grid complex with integer coefficients counts every empty rectangle with a sign. The signs
have to obey three rules on pairs of rectangles that can be composed, and a choice of signs
obeying them is a sign assignment.

## Main definitions

* `Grid.compositeChain`: the two-chain of the composite of two empty rectangles.
* `Grid.IsSignAssignment`: the rules (Sq), (V) and (H) for a function from the empty rectangles
  to the signs.
-/

namespace Grid

variable {n : ℕ}

/-- The two-chain of the composite `r₁ ∗ r₂` of an empty rectangle `r₁` from the generator `x` to
the generator `y` and an empty rectangle `r₂` from `y` to the generator `z`, on the toroidal grid
of grid number `n`. It is a function on the `n * n` squares of the torus: the multiplicity of a
square is the number of the rectangles `r₁`, `r₂` in which it lies. The multiplicities of the two
rectangles are added in `ℕ`, so that a square lying in both has multiplicity `2`. The composite
itself is the domain from `x` to `z` with this two-chain. -/
def compositeChain {x y z : Equiv.Perm (Fin n)} (r₁ : EmptyRect x y) (r₂ : EmptyRect y z)
    (q : Fin n × Fin n) : ℕ :=
  (if q ∈ r₁.1.squares then 1 else 0) + (if q ∈ r₂.1.squares then 1 else 0)

/-- A sign assignment, also called a true sign assignment, on the toroidal grid of grid number
`n`. The generators are the permutations of `Fin n`, and `S` is a function to the signs `±1`, the
units of `ℤ`, from the set `Rect°` of all empty rectangles: the disjoint union of the sets
`EmptyRect x y` over all pairs of generators, an element of which is an empty rectangle taken
with its initial generator `x` and its final generator `y`. Two composites `r₁ ∗ r₂` are equal
when they have the same initial generator, the same final generator and the same two-chain
`Grid.compositeChain`. The function `S` is a sign assignment when it has three properties.

* `sq`: if `r₁`, `r₂`, `r₁'`, `r₂'` are four pairwise distinct elements of `Rect°`, where `r₂`
  starts at the generator at which `r₁` ends and `r₂'` at the one at which `r₁'` ends, and if
  the composites `r₁ ∗ r₂` and `r₁' ∗ r₂'` are equal, then `S r₁ * S r₂ = -(S r₁' * S r₂')`.
* `vertical`: if `r₁ ∗ r₂` leads from a generator back to itself and is a vertical annulus, its
  two-chain being one column of the torus with multiplicity one, then `S r₁ * S r₂ = -1`.
* `horizontal`: if `r₁ ∗ r₂` leads from a generator back to itself and is a horizontal annulus,
  its two-chain being one row of the torus with multiplicity one, then `S r₁ * S r₂ = 1`.

Only the grid number enters, not the markings of a grid diagram.

See more: most-combinatorial-link-floer p.25
See more: most-combinatorial-link-floer p.25
Convention: a square of the torus is named by the pair of the vertical circle on its left and the horizontal circle below it, so that the column `c` consists of the squares `(c, j)` and the row `c` of the squares `(i, c)`; for `n ≤ 1` there is no rectangle, and every function is a sign assignment. -/
structure IsSignAssignment {n : ℕ} (S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ) :
    Prop where
  /-- Property (Sq): the two ways of cutting a domain into two empty rectangles have opposite
  products of signs. -/
  sq : ∀ (x y y' z : Equiv.Perm (Fin n)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y z)
      (r₁' : EmptyRect x y') (r₂' : EmptyRect y' z),
      [(⟨x, y, r₁⟩ : Σ x y : Equiv.Perm (Fin n), EmptyRect x y), ⟨y, z, r₂⟩, ⟨x, y', r₁'⟩,
        ⟨y', z, r₂'⟩].Nodup →
      (∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = compositeChain r₁' r₂' q) →
      S ⟨x, y, r₁⟩ * S ⟨y, z, r₂⟩ = -(S ⟨x, y', r₁'⟩ * S ⟨y', z, r₂'⟩)
  /-- Property (V): the two rectangles of a vertical annulus, the column `c`, have product of
  signs `-1`. -/
  vertical : ∀ (x y : Equiv.Perm (Fin n)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x) (c : Fin n),
      (∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.1 = c then 1 else 0) →
      S ⟨x, y, r₁⟩ * S ⟨y, x, r₂⟩ = -1
  /-- Property (H): the two rectangles of a horizontal annulus, the row `c`, have product of
  signs `1`. -/
  horizontal : ∀ (x y : Equiv.Perm (Fin n)) (r₁ : EmptyRect x y) (r₂ : EmptyRect y x) (c : Fin n),
      (∀ q : Fin n × Fin n, compositeChain r₁ r₂ q = if q.2 = c then 1 else 0) →
      S ⟨x, y, r₁⟩ * S ⟨y, x, r₂⟩ = 1

end Grid
