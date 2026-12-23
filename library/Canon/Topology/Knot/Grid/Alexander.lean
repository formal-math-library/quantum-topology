import Canon.Topology.Knot.Grid.Diagram
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace GridDiagram

variable {m : ℕ}

/-- The horizontal line between rows `j` and `j + 1` crosses the vertical segment of column `i`:
that segment joins the `O` and the `X` of column `i`, so it is crossed exactly when the lower of
their rows is at most `j` and the upper is above `j`. The relation of position `j` is the product of
the generators of the columns it crosses, from left to right.
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §6, proof of Proposition 6.2 (pdf p. 50).
Catalogue: qt-def-alexander-polynomial-of-a-grid-diagram. -/
def Crosses (G : GridDiagram (m + 1)) (j : Fin m) (i : Fin (m + 1)) : Prop :=
  min (G.O i) (G.X i) ≤ j.castSucc ∧ j.castSucc < max (G.O i) (G.X i)

/-- Whether a line crosses a vertical segment is decidable: it compares rows in `Fin (m + 1)`.

See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §6, proof of Proposition 6.2 (pdf p. 50).
Catalogue: qt-def-alexander-polynomial-of-a-grid-diagram. -/
instance instDecidableCrosses (G : GridDiagram (m + 1)) (j : Fin m) (i : Fin (m + 1)) :
    Decidable (G.Crosses j i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The exponent of the image of the generator of column `i` in the abelianisation: `t_c` for the
component `c` of column `i` when its strand runs upwards (its `X` below its `O`), `t_c⁻¹` when it
runs downwards. Which direction goes to `t_c` is a choice of the library; the quoted sentence
leaves it open; p. 51 pairs upwards with t_i − 1, as here.
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §6, proof of Proposition 6.2 (pdf p. 51).
Catalogue: qt-def-alexander-polynomial-of-a-grid-diagram. -/
def strandExponent (G : GridDiagram (m + 1)) (i : Fin (m + 1)) : G.Component → ℤ :=
  Pi.single (G.componentOf i) (if G.X i < G.O i then 1 else -1)

/-- The abelianised Fox matrix of the grid's presentation, in the print's closed form: rows are
the relations (positions between rows), columns the generators (columns of the grid). The entry
at `(j, i)` is `0` when the line `j` does not cross column `i`; otherwise it is the image of the
initial portion of the relation `j` before the generator of column `i`, the monomial whose
exponent is the sum of the exponents of the columns to the left of `i` that the line crosses.
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §6, proof of Proposition 6.2 (pdf pp. 50–51).
Catalogue: qt-def-alexander-polynomial-of-a-grid-diagram. -/
noncomputable def foxMatrix (G : GridDiagram (m + 1)) :
    Matrix (Fin m) (Fin (m + 1)) (AddMonoidAlgebra ℤ (G.Component → ℤ)) :=
  fun j i =>
    if G.Crosses j i then
      AddMonoidAlgebra.single
        (∑ k ∈ Finset.univ.filter (fun k => k < i ∧ G.Crosses j k), G.strandExponent k) 1
    else 0

/-- The determinant of the maximal minor of the abelianised Fox matrix that deletes the column
`i₀`: the `m × m` matrix of the remaining columns, in their order.
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §6, proof of Proposition 6.2 (pdf p. 51).
Catalogue: qt-def-alexander-polynomial-of-a-grid-diagram. -/
noncomputable def alexanderMinor (G : GridDiagram (m + 1)) (i₀ : Fin (m + 1)) :
    AddMonoidAlgebra ℤ (G.Component → ℤ) :=
  (G.foxMatrix.submatrix id i₀.succAbove).det

/-- `Δ` is an Alexander polynomial of the knot that the grid `G` presents: `G` has one component,
and for some column `i₀` the determinant of the maximal minor deleting `i₀` is `Δ` up to a factor
`±t^k`. This passage gives the polynomial only up to that factor;
See more: Manolescu–Ozsváth–Szabó–Thurston, On combinatorial link Floer homology,
  §6, proof of Proposition 6.2 (pdf p. 51).
Catalogue: qt-def-alexander-polynomial-of-a-grid-diagram. -/
def IsKnotAlexanderPolynomial (G : GridDiagram (m + 1))
    (Δ : AddMonoidAlgebra ℤ (G.Component → ℤ)) : Prop :=
  Subsingleton G.Component ∧
    ∃ i₀ : Fin (m + 1), ∃ ε : ℤˣ, ∃ k : G.Component → ℤ,
      G.alexanderMinor i₀ = AddMonoidAlgebra.single k (ε : ℤ) * Δ

end GridDiagram
