/-
Vertex bases for small families of changemakers.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Intervals

/-!
# Vertex bases for small families of changemakers

Greene sorts the changemakers whose orthogonal lattice is linear into families by the form of their
standard basis `v₁, …, vₙ`, and turns the standard basis of each family into a vertex basis.  This
file has the vertex bases of three families with a gappy vector `v_g`.  In each of them a vector
`vᵢ` other than `v_g` is the sum of `-eᵢ` and the `|vᵢ| - 1` unit vectors of the next smaller
indices.

## Main definitions

* `Published3.Changemaker.vertexBasisIIIa v g n`
* `Published3.Changemaker.vertexBasisIVa v s g n`
* `Published3.Changemaker.triangleVertexBasis v s n`
-/

namespace Published3.Changemaker

variable {V : Type*} [AddCommGroup V] (v : ℕ → V)

/-- The vertex basis `v₁, v_g, -v₂, v₃, …, v_{g-1}, v_{g+1}, …, vₙ` of the family of changemakers
with `v_g = -e_g + e_{g-1} + ⋯ + e₃ + e₁` and the norms `|v₂| = |v_{g+1}| = 3` and `|v₃| = 4`, all
other norms being `2`.  They are of Berge type III(a).

See more: greene-lens-space-realization p.52
Convention: `v` is any sequence in a group, in the source the standard basis `v₁, …, vₙ` of such a changemaker. -/
def vertexBasisIIIa (g n : ℕ) : List V :=
  [v 1, v g, -v 2] ++ (List.Ico 3 g ++ List.Ico (g + 1) (n + 1)).map v

/-- The vertex basis `-v₁, …, -vₛ₋₁, -vₛ₊₁, v_g, vₛ, vₛ₊₂, …, v_{g-1}, v_{g+1}, …, vₙ` of the family
of changemakers with `v_g = -e_g + e_{g-1} + ⋯ + eₛ₊₂ + eₛ` and the norms `|vₛ| = s + 1` and
`|vₛ₊₁| = |vₛ₊₂| = |v_{g+1}| = 3`, all other norms being `2`.  They are of Berge type IV(a).

See more: greene-lens-space-realization p.51
Convention: `v` is any sequence in a group, in the source the standard basis `v₁, …, vₙ` of such a changemaker. -/
def vertexBasisIVa (s g n : ℕ) : List V :=
  (List.Ico 1 s ++ [s + 1]).map (-v ·) ++ [v g, v s] ++
    (List.Ico (s + 2) g ++ List.Ico (g + 1) (n + 1)).map v

/-- The vertex basis `vₛ, vₛ₊₁, -(v₁ + ⋯ + vₛ₋₁ + vₛ₊₁ + vₛ₊₂), v₁, …, vₛ₋₁, vₛ₊₃, …, vₙ` of the
family of changemakers with `vₛ₊₂ = -eₛ₊₂ + eₛ₊₁ + eₛ₋₁` and the norms `|vₛ| = s + 1` and
`|vₛ₊₃| = 5`, all other norms being `2`.  In this family the pairing graph has a triangle.

See more: greene-lens-space-realization p.52
Convention: `v` is any sequence in a group, in the source the standard basis of such a changemaker; the first three vectors are printed with other signs, which do not give the norms and products of the table. -/
def triangleVertexBasis (s n : ℕ) : List V :=
  [v s, v (s + 1), -(∑ i ∈ Finset.Ico 1 s, v i + v (s + 1) + v (s + 2))] ++
    (List.Ico 1 s ++ List.Ico (s + 3) (n + 1)).map v

end Published3.Changemaker
