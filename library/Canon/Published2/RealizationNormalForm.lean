import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Real.Basic

/-!
# The normal form of a point of the geometric realisation

The points of the geometric realisation of a simplicial set are represented by pairs of a simplex
and a point of the topological simplex of the same dimension. Each of them has exactly one
representative for which the simplex is non-degenerate and the point is interior.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.RealizationNormalForm

/-- A point of the geometric realisation of a simplicial set `X` in **normal form**: a
non-degenerate simplex of `X` together with an interior point of the topological simplex of the same
dimension, that is, a point with positive barycentric coordinates.

See more: standard textbooks -/
structure Point (X : SSet.{u}) where
  /-- The non-degenerate simplex. -/
  simplex : X.N
  /-- The point of the topological simplex. -/
  point : stdSimplex ℝ (Fin (simplex.dim + 1))
  /-- The point is interior: its barycentric coordinates are positive. -/
  pos (i : Fin (simplex.dim + 1)) : 0 < point i

/-- The pair of an `n`-simplex `x` of `X` and a point `z` of the topological `n`-simplex has the
**normal form** `P`: there is a face of `x`, given by an injection `δ`, with `z` in its interior, at
the point `w` say, and this face is a degeneracy of the simplex of `P`, given by a surjection `σ`
that sends `w` to the point of `P`.

See more: standard textbooks -/
def HasNormalForm {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1)))
    (P : Point X) : Prop :=
  ∃ (m : ℕ) (δ : ⦋m⦌ ⟶ ⦋n⦌) (σ : ⦋m⦌ ⟶ ⦋P.simplex.dim⦌) (w : stdSimplex ℝ (Fin (m + 1))),
    Mono δ ∧ stdSimplex.map δ w = z ∧ (∀ i, 0 < w i) ∧
    Epi σ ∧ X.map δ.op x = X.map σ.op P.simplex.simplex ∧ stdSimplex.map σ w = P.point

end Published2.RealizationNormalForm
