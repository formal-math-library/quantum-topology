import Canon.WKnot.GaussDiagram
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The polynomial `A(K)` of a long w-knot diagram, indexed by its arrows

Bar-Natan and Dancso attach to a long w-knot diagram `K` the Laurent polynomial
`A(K)(X) = det (I + T (I - X ^ (-S)))` (*Finite type invariants of w-knotted objects I*,
Definition 3.23), where the crossings are numbered in any order. This file gives the
polynomial in a form that needs no numbering: the rows and columns of the matrices are the
arrows of the Gauss diagram themselves.

## Main definitions

* `WKnot.LongGaussDiagram.arrowAlexander`: the polynomial `A(K)`, as a determinant of
  matrices indexed by the arrows of the Gauss diagram.
-/

namespace WKnot

namespace LongGaussDiagram

/-- The arrows of a Gauss diagram, one for each crossing: the pairs of a number and a sign
that the tails of its word carry. -/
abbrev Arrow (K : LongGaussDiagram) : Type :=
  {a : ℕ × ℤˣ // a ∈ tails K.word}

/-- The place of the tail of an arrow along the skeleton, counted from `0`: the moment at
which the diagram passes over at the crossing. -/
def tailPlace (K : LongGaussDiagram) (a : K.Arrow) : ℕ :=
  K.word.idxOf (Sum.inl a.1)

/-- The place of the head of an arrow along the skeleton, counted from `0`: the moment at
which the diagram passes under at the crossing. -/
def headPlace (K : LongGaussDiagram) (a : K.Arrow) : ℕ :=
  K.word.idxOf (Sum.inr a.1)

/-- The **polynomial `A(K)`** of a long w-knot diagram `K`, given by its Gauss diagram: the
Laurent polynomial `det (I + T (I - X ^ (-S)))` in `X` with integer coefficients. The rows
and columns are the arrows of the diagram. The entry `T a b` is `1` when the head of the
arrow `b` lies strictly between the two ends of the arrow `a`, and `0` otherwise. The matrix
`S` is diagonal, with entry `s d` at an arrow of sign `s`, where `d = 1` when the tail of
the arrow comes before its head along the skeleton and `d = -1` otherwise.

See more: bar-natan-dancso-w-knotted-i p.36
See more: bar-natan-dancso-w-knotted-i p.36
Convention: the rows and columns of the matrices are the arrows themselves, so no numbering of the crossings is chosen; a numbering only renames the rows and columns, and the determinant is the same for each. -/
noncomputable def arrowAlexander (K : LongGaussDiagram) : LaurentPolynomial ℤ :=
  (1 + Matrix.of (fun a b : K.Arrow =>
        if min (K.tailPlace a) (K.headPlace a) < K.headPlace b ∧
            K.headPlace b < max (K.tailPlace a) (K.headPlace a) then
          (1 : LaurentPolynomial ℤ) else 0) *
      (1 - Matrix.diagonal fun a : K.Arrow =>
        LaurentPolynomial.T (-((a.1.2 : ℤ) * if K.tailPlace a < K.headPlace a then 1 else -1)))).det

end LongGaussDiagram

end WKnot
