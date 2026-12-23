import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cubical lattice and its dual

The hyperplanes on which one coordinate is an integer divide `ℝ^d` into unit cubes. The cells of
this division are the elementary cubes: points, edges, squares, and so on. A cube is written as a
pair `(p, S)` of its lowest vertex `p`, a point with integer coordinates, and of the set `S` of the
directions in which it has length one; it is a single point in the other directions. Its dimension
is the number of elements of `S`.

The dual lattice is the same division moved by `(1/2, …, 1/2)`. A cube has the same centre as
exactly one cube of the dual lattice that extends in the remaining directions, its dual cell.

## Main definitions

* `Published2.CubicalLattice.boundary`: the boundary of a cubical chain.
* `Published2.CubicalLattice.coboundary`: the coboundary of a cubical cochain.
* `Published2.CubicalLattice.dual`: the dual of a chain, a chain of the dual lattice.
* `Published2.CubicalLattice.dualBoundary`: the boundary of the dual chain.
-/

namespace Published2.CubicalLattice

variable {d : ℕ} (R : Type*) [CommRing R]

/-- The **boundary** of a cubical chain, a finite linear combination of cubes of the lattice in
`ℝ^d`. The boundary of a cube is the sum, over the directions `i` in which it extends, of its face
at the upper end of the direction `i` minus its face at the lower end, with the sign `(-1) ^ m`,
where `m` is the number of directions of the cube that come before `i`. Chains of all dimensions are
taken together, and the boundary lowers the dimension by one.

Original citation: Kaczynski, Mischaikow, Mrozek, Computational Homology.
See more: Wang and Wei, Objective-oriented persistent homology, arXiv:1412.2368, Definition III.3;
Hiraoka and Tsunoda, Limit theorems for random cubical homology, arXiv:1612.08485; Gathmann,
Algebraic Topology of Smooth Manifolds -/
noncomputable def boundary :
    ((Fin d → ℤ) × Finset (Fin d) →₀ R) →ₗ[R] ((Fin d → ℤ) × Finset (Fin d) →₀ R) :=
  Finsupp.linearCombination R fun Q => ∑ i ∈ Q.2, (-1 : R) ^ (Q.2.filter (· < i)).card •
    (Finsupp.single (Q.1 + Pi.single i 1, Q.2.erase i) 1 - Finsupp.single (Q.1, Q.2.erase i) 1)

/-- The **coboundary** of a cubical cochain, a function `f` on the cubes of the lattice with values
in an abelian group. Its value at a cube is the value of `f` at the boundary of the cube, the sum of
the values at the upper faces minus those at the lower faces, with the signs of the boundary. On a
square it is the sum of the values of `f` at the four edges, run through in one direction of
rotation.

See more: standard textbooks -/
def coboundary {A : Type*} [AddCommGroup A] (f : (Fin d → ℤ) × Finset (Fin d) → A)
    (Q : (Fin d → ℤ) × Finset (Fin d)) : A :=
  ∑ i ∈ Q.2, (-1 : ℤ) ^ (Q.2.filter (· < i)).card •
    (f (Q.1 + Pi.single i 1, Q.2.erase i) - f (Q.1, Q.2.erase i))

/-- The **dual chain** of a cubical chain in `ℝ^d`, a chain of the dual lattice. The dual cell of a
cube of dimension `k` is the cube of dimension `d - k` with the same centre that extends in the
remaining directions. It is oriented so that the directions of the cube followed by those of the
dual cell, each in increasing order, are a positively oriented basis of `ℝ^d`: the sign is `-1` to
the number of pairs in which a direction of the dual cell comes before one of the cube.

See more: standard textbooks
Convention: the vertex `q` of the dual lattice is the point `q + (1/2, …, 1/2)`; the cube comes before its dual cell in the orientation. -/
noncomputable def dual :
    ((Fin d → ℤ) × Finset (Fin d) →₀ R) →ₗ[R] ((Fin d → ℤ) × Finset (Fin d) →₀ R) :=
  Finsupp.linearCombination R fun Q =>
    Finsupp.single (fun i => if i ∈ Q.2 then Q.1 i else Q.1 i - 1, Q.2ᶜ)
      ((-1) ^ ((Q.2 ×ˢ Q.2ᶜ).filter fun x => x.2 < x.1).card)

/-- The **boundary of the dual chain** of a cubical chain. In dimension three it takes an edge of
the lattice to the four edges around its dual square, and a chain of edges to the boundary of the
dual chain of squares.

See more: standard textbooks -/
noncomputable def dualBoundary :
    ((Fin d → ℤ) × Finset (Fin d) →₀ R) →ₗ[R] ((Fin d → ℤ) × Finset (Fin d) →₀ R) :=
  boundary R ∘ₗ dual R

end Published2.CubicalLattice
