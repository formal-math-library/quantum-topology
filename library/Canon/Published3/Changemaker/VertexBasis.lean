/-
Vertex bases of linear lattices of integer vectors, and the number that they give to a changemaker.
-/
import Canon.Published3.Lisca.LinearLattice

/-!
# Vertex bases

A linear lattice has a basis in which each vector has a product other than zero with itself and its
neighbours only.  Greene finds the changemakers whose orthogonal lattice is linear by turning the
standard basis of this lattice into such a vertex basis `x₁, …, xₙ`.  The norms `|xᵢ|` are the
entries of the continued fraction of `p / q` for the lens space `L(p, q)`, and the first coordinates
of the `xᵢ` give the homology class of the knot in it.

## Main definitions

* `Published3.IsVertexBasis L x`: the vectors in the list `x` are a vertex basis of the lattice `L`.
* `Published3.continuant a`: the numerator of the continued fraction `[a₁, …, aₙ]⁻`.
* `Published3.vertexBasisClass x`: the number `k` of a vertex basis.
-/

namespace Published3

open Matrix

/-- The integer vectors `x₁, …, xₙ` are a **vertex basis** of the lattice `L`, a group of integer
vectors: they generate `L`, their norms `|xᵢ| = ⟨xᵢ, xᵢ⟩` are at least `2`, and their other products
are `⟨xᵢ, xᵢ₊₁⟩ = -1` and `⟨xᵢ, xⱼ⟩ = 0` for `j > i + 1`.  A lattice with a vertex basis is the
linear lattice with the weights `|x₁|, …, |xₙ|`.

See more: greene-lens-space-realization p.14
See more: greene-lens-space-realization p.6
See more: greene-lens-space-realization p.44
Convention: vertex bases of one linear lattice, with its vectors in their order; the source also has vertex bases of sums of linear lattices. -/
structure IsVertexBasis {κ : Type*} [Fintype κ] (L : Submodule ℤ (κ → ℤ)) (x : List (κ → ℤ)) :
    Prop where
  /-- The vectors generate the lattice. -/
  span_eq : Submodule.span ℤ {v | v ∈ x} = L
  /-- The norms are at least `2`. -/
  two_le : ∀ v ∈ x, 2 ≤ v ⬝ᵥ v
  /-- The products of the vectors are those of the generators of a linear lattice. -/
  gram_eq : (Matrix.of fun i j : Fin x.length => x[i] ⬝ᵥ x[j]) =
    Lisca.linearLattice fun i : Fin x.length => x[i] ⬝ᵥ x[i]

/-- The numerator `N[a₁, …, aₙ]⁻` of the continued fraction `a₁ - 1/(a₂ - 1/(⋯ - 1/aₙ))`.  With
`pᵢ = N[a₁, …, aᵢ]⁻` one has `p₀ = 1`, `p₁ = a₁` and `pᵢ = aᵢ pᵢ₋₁ - pᵢ₋₂`.

See more: greene-lens-space-realization p.44
See more: greene-lens-space-realization p.47
Convention: the entries are any integers, the source's being at least `2`. -/
def continuant (a : List ℤ) : ℤ :=
  (Plumbing.chainPair a).1

/-- The number `k = ∑ᵢ pᵢ₋₁ ⟨xᵢ, e₀⟩` of a vertex basis `x₁, …, xₙ` of the lattice of the integer
vectors orthogonal to a changemaker, where `pᵢ = N[|x₁|, …, |xᵢ|]⁻`.  If the changemaker comes from
a surgery along a knot `K` in the lens space `L(p, q)` which produces the 3-sphere, then `k` is the
homology class of `K`, as a multiple of the core of a Heegaard solid torus.

See more: greene-lens-space-realization p.44
See more: greene-lens-space-realization p.10
Convention: `k` is an integer; the source reads it modulo `p`, and an unoriented knot has the classes `k` and `-k`. -/
def vertexBasisClass {n : ℕ} (x : List (Fin (n + 1) → ℤ)) : ℤ :=
  ∑ i : Fin x.length, continuant ((x.map fun v => v ⬝ᵥ v).take i) * x[i] 0

end Published3
