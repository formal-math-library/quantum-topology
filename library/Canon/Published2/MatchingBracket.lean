/-
Bracket monomials: products of maximal minors, and the bracket monomial of a crossingless matching.
-/
import Canon.Skein.Spider.TemperleyLieb

/-!
# Bracket monomials

The bracket `[i₁ … i_d]` of a configuration of vectors of a `d`-dimensional space is the determinant
of the vectors with the numbers `i₁, …, i_d`. The invariants of `SL(d)` are spanned by the products
of brackets. In the plane the brackets have two entries, and a matching of the vectors gives such a
product: one bracket for each arc.

## Main definitions

* `Published2.MatchingBracket.monomial v T`: the product of the brackets of the rows of the tableau
  `T`.
* `Published2.MatchingBracket.ofMatching v m`: the product of the brackets of the arcs of the
  crossingless matching `m`.
-/

namespace Published2.MatchingBracket

variable {R : Type*} [CommRing R]

/-- The **bracket monomial** of a tableau `T`, a list of rows of `d` indices: the product of the
brackets `[i₁ … i_d]` of its rows, the determinants of the matrices with the rows
`v i₁, …, v i_d`.

See more: standard textbooks
Convention: `v` is any matrix with `d` columns, the list of the coordinates of a configuration of vectors; for the matrix `Matrix.mvPolynomialX` of independent variables the bracket monomials are polynomials. The rows of a tableau need not be increasing. -/
def monomial {ι : Type*} {d : ℕ} (v : Matrix ι (Fin d) R) (T : List (Fin d → ι)) : R :=
  (T.map fun i => (v.submatrix i id).det).prod

/-- The **bracket monomial of a crossingless matching** of `n` vectors of the plane: the product of
the brackets `[i j]` of its arcs, `i < j` being the ends of the arc.

See more: standard textbooks -/
def ofMatching {n : ℕ} (v : Matrix (Fin n) (Fin 2) R) (m : Spider.CrossinglessMatching n) : R :=
  ∏ i with i < m.partner i, (v.submatrix ![i, m.partner i] id).det

end Published2.MatchingBracket
