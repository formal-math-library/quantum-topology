/-
The edgewise subdivision of an ordered simplex.
-/
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The edgewise subdivision of an ordered simplex

The edgewise subdivision cuts a simplex with ordered vertices `v 0, …, v d` into `k ^ d` simplices
of equal volume, so that every edge is cut into `k` equal parts. Its simplices are listed by colour
schemes: matrices with `k` rows and a column for each vertex of the small simplex, which is the
mean of the vertices `v c` for the colours `c` in the column.

## Main definitions

* `Published2.EdgewiseSubdivision.IsColorScheme χ`: the matrix `χ` is a colour scheme.
* `Published2.EdgewiseSubdivision.simplex χ v`: the simplex of the subdivision.
* `Published2.EdgewiseSubdivision.orientation χ`: its orientation, compared with the given simplex.
* `Published2.EdgewiseSubdivision.pullback k f`: the pullback of a cochain.
-/

open Finset

noncomputable section

namespace Published2.EdgewiseSubdivision

variable {k d : ℕ}

/-- A *colour scheme* for a simplex of dimension `d` whose edges are cut into `k` parts: a matrix
with `k` rows and `d + 1` columns whose entries, the colours, are the numbers of the vertices. Read
row by row the colours never decrease, and the columns are pairwise different.

See more: standard notion (H. Edelsbrunner, D. R. Grayson, Edgewise subdivision of a simplex) -/
structure IsColorScheme (χ : Fin k → Fin (d + 1) → Fin (d + 1)) : Prop where
  monotone : Monotone fun p : Fin k ×ₗ Fin (d + 1) => χ (ofLex p).1 (ofLex p).2
  injective : Function.Injective fun j i => χ i j

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The simplex of the *edgewise subdivision* of `v` with the colour scheme `χ`: its vertex `j` is
the mean of the vertices of `v` with the colours of the column `j`. For `k = 2` this is the vertex
or the midpoint of the edge with the two colours.

See more: standard notion (H. Edelsbrunner, D. R. Grayson, Edgewise subdivision of a simplex)
Convention: the source has `k ≥ 1`; for `k = 0` the mean of no points is an arbitrary point. -/
def simplex (χ : Fin k → Fin (d + 1) → Fin (d + 1)) (v : Fin (d + 1) → P) (j : Fin (d + 1)) : P :=
  univ.centroid ℝ fun i => v (χ i j)

/-- The *orientation* of the simplex with the colour scheme `χ`, compared with that of the
subdivided simplex: the sign of the determinant of the numbers of entries of each colour in each
column, which are `k` times the barycentric coordinates of the vertices.

See more: standard notion (H. Edelsbrunner, D. R. Grayson, Edgewise subdivision of a simplex) -/
def orientation (χ : Fin k → Fin (d + 1) → Fin (d + 1)) : SignType :=
  SignType.sign (Matrix.of fun j c => (#{i | χ i j = c} : ℤ)).det

open Classical in
/-- The *pullback* of a cochain `f`, a function of ordered simplices, along the chain map of the
edgewise subdivision: the sum of the values of `f` on the simplices of the subdivision, with the
signs of their orientations.

See more: standard notion (H. Edelsbrunner, D. R. Grayson, Edgewise subdivision of a simplex)
Convention: the source has `k ≥ 1`; for `k = 0` the pullback is zero. -/
def pullback (k : ℕ) {A : Type*} [AddCommGroup A] (f : (Fin (d + 1) → P) → A)
    (v : Fin (d + 1) → P) : A :=
  ∑ χ : Fin k → Fin (d + 1) → Fin (d + 1) with IsColorScheme χ,
    (orientation χ : ℤ) • f (simplex χ v)

end Published2.EdgewiseSubdivision

end
